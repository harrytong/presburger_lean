#!/usr/bin/env python3
"""Generate and run checks for this project's column-zero Lean declarations.

This is a project-specific inventory/checkpoint generator, NOT a Lean parser.
Only Lean can elaborate the generated files and check their proof terms.
Python 3.9+; standard library only. Run from any directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "Presburger.lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*"
    r"(def|abbrev|inductive|structure|theorem|lemma|instance)\s+([^\s(:{]+)"
)
COMMAND = re.compile(
    r"^(?:module\s*$|public import\s|@\[expose\] public section\s*$|namespace\s|end(?:\s|$)|example\s|#|import\s|set_option\s)"
)


def mask_comments_strings(text):
    """Preserve offsets/newlines, including nested Lean block comments."""
    out = list(text)
    i, depth, quoted = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i + 2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif quoted:
            if text[i] == "\\":
                out[i:i + 2] = ["\n" if c == "\n" else " " for c in text[i:i + 2]]
                i += 2
            else:
                quoted = text[i] != '"'
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i:i + 2] = "  "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out[i:end] = " " * (end - i)
            i = end
        elif text[i] == '"':
            out[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    if depth or quoted:
        raise ValueError("Unclosed block comment or string")
    return "".join(out)


def inventory(text):
    masked = mask_comments_strings(text)
    prohibited = re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|native_decide)\b", masked)
    if prohibited:
        line = masked.count("\n", 0, prohibited.start()) + 1
        raise ValueError(f"Review required: {prohibited.group()} at source line {line}")
    stack, commands, declarations = [], [], []
    offset = 0
    for lineno, line in enumerate(masked.splitlines(keepends=True), 1):
        match = DECL.match(line)
        if match or COMMAND.match(line):
            commands.append(offset)
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif re.match(r"^end(?:\s|$)", line):
            name = line.split()[1:]
            if not stack or (name and name[0] != stack[-1]):
                raise ValueError(f"Unsupported namespace ending at line {lineno}")
            stack.pop()
        elif match:
            kind, name = match.groups()
            declarations.append(dict(kind=kind, name=".".join(stack + [name]),
                                     line=lineno, offset=offset, namespaces=list(stack)))
        elif line.strip() and not line[0].isspace() and not COMMAND.match(line):
            raise ValueError(f"Unrecognized top-level syntax at line {lineno}; update inventory generator")
        offset += len(line)
    if stack:
        raise ValueError("Unclosed namespace")
    for declaration in declarations:
        declaration["end_offset"] = next((p for p in commands if p > declaration["offset"]), len(text))
    return declarations


def inspection(names):
    return "\n".join(f"#check {name}\n#print axioms {name}" for name in names) + "\n"


def prepare():
    text = SOURCE.read_text(encoding="utf-8")
    audit = ROOT / "audit"
    audit.mkdir(parents=True, exist_ok=True)
    source_hash = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    report = audit / "run.json"
    prior = json.loads(report.read_text(encoding="utf-8")) if report.exists() else {}
    if prior.get("source_sha256") != source_hash:
        report.write_text(json.dumps(dict(
            source_sha256=source_hash, status="PREPARED_NOT_RUN", checks=[],
            previous_status=prior.get("status"),
            previous_source_sha256=prior.get("source_sha256"),
            reason="Source changed or has no run record; prior checks do not certify this source."
        ), indent=2) + "\n", encoding="utf-8")
    try:
        declarations = inventory(text)
    except ValueError as error:
        report.write_text(json.dumps(dict(
            source_sha256=source_hash, status="STATIC_CHECK_FAILED", checks=[],
            reason=str(error)
        ), indent=2) + "\n", encoding="utf-8")
        raise
    checkpoints = audit / "checkpoints"
    checkpoints.mkdir(parents=True, exist_ok=True)
    for old in checkpoints.glob("*.lean"):
        old.unlink()
    records = []
    for item in declarations:
        if item["kind"] not in {"theorem", "lemma"}:
            continue
        path = checkpoints / f"{len(records) + 1:03d}_{item['name'].replace('.', '_')}.lean"
        # Predecessors are deliberately retained; later declarations cannot
        # conceal a failure or supply an accidental forward dependency.
        prefix = text[:item["end_offset"]]
        last_code_end = len(mask_comments_strings(prefix).rstrip())
        prefix = prefix[:last_code_end] + "\n"
        endings = "".join(f"\nend {n}" for n in reversed(item["namespaces"]))
        path.write_text(prefix + endings + "\n\n" + inspection([item["name"]]), encoding="utf-8")
        records.append(dict(name=item["name"], source_line=item["line"], file=path.relative_to(ROOT).as_posix()))
    names = [d["name"] for d in declarations]
    obligations = [d["name"] for d in declarations
                   if d["name"].endswith(("Obligation", "Claim", "ExistentialEliminator", "Complexity.Model"))]
    (ROOT / "Audit.lean").write_text(
        "-- Generated by verify.py. Inspect types as well as axiom reports.\n"
        "import Presburger\nset_option pp.explicit true\nset_option pp.universes true\n\n"
        + inspection(names) + "\n-- Inspect assumptions and unproved specifications in full.\n"
        + "\n".join(f"#print {n}" for n in obligations) + "\n", encoding="utf-8")
    manifest = dict(source_sha256=source_hash,
                    declarations=[{k: d[k] for k in ("kind", "name", "line")} for d in declarations],
                    checkpoints=records, allowed_foundational_axioms=sorted(ALLOWED_AXIOMS),
                    warning="Generation and static scanning are not Lean verification.")
    (audit / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Prepared {len(records)} theorem checkpoints and {len(names)} declaration inspections.", flush=True)
    return manifest


def axiom_name(printed):
    token = printed.strip()
    # Each of these two polymorphic axioms declares one universe parameter.
    match = re.fullmatch(r"(Classical\.choice|Quot\.sound)\.\{[A-Za-z_][\w']*\}", token)
    return match.group(1) if match else token


def inspect_axiom_output(output, names):
    """Fail closed if an expected report is absent or unrecognized."""
    for name in names:
        pattern = (r"['`]?" + re.escape(name) + r"['`]?\s+"
                   r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
        match = re.search(pattern, output)
        if not match:
            raise ValueError(f"Missing/unrecognized axiom report for {name}; inspect log")
        found = {axiom_name(v) for v in (match.group(1) or "").split(",") if v.strip()}
        unexpected = found - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"Unexpected axiom dependencies of {name}: {sorted(unexpected)}")


def read_json(path):
    if not path.exists():
        return {}
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (ValueError, OSError) as error:
        raise ValueError(f"Cannot read {path}: {error}") from error


def previous_target():
    """Read BEFORE prepare() replaces the manifest or invalidates run.json.

    The durable cursor survives source edits and --prepare. Legacy runs are
    resolved through their old manifest, using theorem names rather than numbers.
    """
    audit = ROOT / "audit"
    cursor = read_json(audit / "resume.json")
    if cursor:
        return cursor
    prior = read_json(audit / "run.json")
    checks = prior.get("checks", [])
    if not checks:
        return {}
    label = checks[-1].get("check", "")
    if label in {"build", "axioms_and_types"}:
        return {"phase": "final"}
    match = re.fullmatch(r"lemma_(\d+)", label)
    if match:
        old = read_json(audit / "manifest.json").get("checkpoints", [])
        index = int(match.group(1)) - 1
        if not 0 <= index < len(old):
            raise ValueError("Cannot map the previous checkpoint; use --from NUMBER explicitly.")
        return {"phase": "checkpoints", "name": old[index]["name"]}
    return {}


def start_checkpoint(manifest, target, number=None):
    checkpoints = manifest["checkpoints"]
    if number is not None:
        if not 1 <= number <= len(checkpoints):
            raise ValueError(f"--from must be between 1 and {len(checkpoints)}")
        return number
    if not target:
        return 1
    if target.get("phase") == "final":
        return len(checkpoints) + 1
    if target.get("phase") == "checkpoints" and target.get("name"):
        for i, item in enumerate(checkpoints, 1):
            if item["name"] == target["name"]:
                return i
        raise ValueError("Previous theorem was removed or renamed; use --from NUMBER explicitly.")
    raise ValueError("Unrecognized resume record; use --from NUMBER explicitly.")


def run(args):
    resume = getattr(args, "resume", False)
    number = getattr(args, "from_checkpoint", None)
    target = previous_target() if resume else {}
    manifest = prepare()
    if args.prepare:
        return 0
    start = (len(manifest["checkpoints"]) + 1 if args.full_only else
             start_checkpoint(manifest, target, number))
    results = dict(source_sha256=manifest["source_sha256"], status="IN_PROGRESS", checks=[],
                   start_checkpoint=start,
                   skipped_separate_checkpoints=start - 1,
                   mode="resume" if resume else "from" if number is not None else
                        "full_only" if args.full_only else "all")
    report = ROOT / "audit" / "run.json"

    def save():
        report.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    save()

    def save_cursor(index):
        cursor = dict(source_sha256=manifest["source_sha256"], phase="final")
        if index <= len(manifest["checkpoints"]):
            cursor.update(phase="checkpoints", name=manifest["checkpoints"][index - 1]["name"])
        (ROOT / "audit" / "resume.json").write_text(json.dumps(cursor, indent=2) + "\n", encoding="utf-8")

    save_cursor(start)
    if start > 1:
        print(f"Skipping {start - 1} separate checkpoints; full build and complete axiom audit still required.", flush=True)
    lake = shutil.which("lake")
    if not lake:
        results["status"] = "NOT_RUN"
        results["reason"] = "Lake/Lean is unavailable on PATH. Install the pinned toolchain and dependencies."
        save()
        print(results["reason"], file=sys.stderr)
        return 2

    def execute(label, argv, names=()):
        print(f"Checking {label}", flush=True)
        proc = subprocess.run(argv, cwd=ROOT, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
        path = ROOT / "audit" / f"{label}.log"
        path.write_text(proc.stdout, encoding="utf-8")
        record = dict(check=label, command=argv, exit_code=proc.returncode,
                      log=path.relative_to(ROOT).as_posix())
        results["checks"].append(record)
        save()
        if proc.returncode:
            raise ValueError(f"{label} failed; see {path}")
        inspect_axiom_output(proc.stdout, names)

    try:
        execute("toolchain", [lake, "env", "lean", "--version"])
        if not args.full_only:
            for i, item in enumerate(manifest["checkpoints"], 1):
                if i < start:
                    continue
                save_cursor(i)
                execute(f"lemma_{i:03d}", [lake, "env", "lean", item["file"]], [item["name"]])
                save_cursor(i + 1)
        save_cursor(len(manifest["checkpoints"]) + 1)
        execute("build", [lake, "build"])
        execute("axioms_and_types", [lake, "env", "lean", "Audit.lean"],
                [d["name"] for d in manifest["declarations"]])
    except (ValueError, OSError) as error:
        results["status"] = "FAILED"
        results["reason"] = str(error)
        save()
        print(error, file=sys.stderr)
        return 1
    results["status"] = "DRAFT_CHECKS_PASSED"
    results["limitation"] = "Checks the current source; correspondence with the paper, machine encodings, and complexity claims require separate review."
    save()
    print("Draft checks passed. Source correspondence, machine encodings, and complexity claims still require review.")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--prepare", action="store_true", help="generate inspections/checkpoints; do not invoke Lean")
    group.add_argument("--full-only", action="store_true", help="skip individual checkpoints; build and audit full draft")
    group.add_argument("--resume", action="store_true", help="resume at the failed/interrupted checkpoint, then full build and audit")
    group.add_argument("--from", dest="from_checkpoint", type=int, metavar="NUMBER",
                       help="start at checkpoint NUMBER, then full build and audit")
    try:
        sys.exit(run(parser.parse_args()))
    except ValueError as error:
        print(error, file=sys.stderr)
        sys.exit(1)
