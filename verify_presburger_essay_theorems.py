#!/usr/bin/env python3
"""Verify the four numbered essay theorems against the built project dependencies.
Run from the proof project with py verify_presburger_essay_theorems.py.
Use --rebuild to force a fresh compilation of the integration module.
"""
from pathlib import Path
from functools import lru_cache
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "audit_presburger_essay_theorems"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

MODULE = "PresburgerEssayTheorems"
REQUIRED = "theorem1 theorem2 theorem3 theorem4"
AXIOM_REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.MULTILINE,
)



def run_lean(lean, args, env, log):
    with log.open("wb") as output:
        result = subprocess.run([lean, *map(str, args)], cwd=ROOT, env=env,
                                stdout=output, stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8", errors="replace")
    if result.returncode or "declaration uses 'sorry'" in text:
        raise ValueError(f"Lean check failed. See {log}")
    return text


def endpoints(source, required):
    text = source.read_text(encoding="utf-8-sig")
    # Public declarations in this module are inside one project namespace.
    namespaces = re.findall(r"^namespace\s+([^\s]+)[ \t]*$", text, re.MULTILINE)
    if len(namespaces) != 1:
        raise ValueError(f"Expected a single project namespace in {source.name}")
    found = re.findall(r"^(?:theorem|lemma)[ \t]+([\w'.]+)", text, re.MULTILINE)
    missing = set(required.split()) - set(found)
    if missing:
        raise ValueError(f"{source.name} is missing expected theorems: {', '.join(sorted(missing))}")
    return [namespaces[0] + "." + name for name in found]


def check_axioms(names, output):
    from verify import axiom_name

    reports = {name: {axiom_name(a) for a in (items or "").split(",") if a.strip()}
               for name, items in AXIOM_REPORT.findall(output)}
    for name in names:
        if name not in reports:
            raise ValueError(f"Missing axiom report for {name}")
        unexpected = reports[name] - ALLOWED
        if unexpected:
            raise ValueError(f"{name} depends on unexpected axioms: {', '.join(sorted(unexpected))}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint(parts):
    return hashlib.sha256(json.dumps(parts, sort_keys=True).encode()).hexdigest()


def compile_module(lean, env, build, force):
    # Project imports use flat module names. Package imports come from the pinned Lake environment.
    config = [ROOT / n for n in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")]
    config = [p for p in config if p.is_file()]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True).strip()
    settings = fingerprint([version, [(p.name, digest(p)) for p in config]])
    receipts = AUDIT / "module-cache"
    receipts.mkdir(exist_ok=True)

    @lru_cache(maxsize=None)
    def parents(module):
        text = (ROOT / (module + ".lean")).read_text(encoding="utf-8-sig")
        names = []
        for line in re.findall(r"^(?:public[ \t]+)?import[ \t]+([^\n]+)", text, re.MULTILINE):
            for name in line.split("--", 1)[0].split():
                if (ROOT / (name + ".lean")).is_file():
                    names.append(name)
        return names

    @lru_cache(maxsize=None)
    def dependency(module):
        # Upstream proof modules have already been built in this project.
        obj = build / (module + ".olean")
        src = ROOT / (module + ".lean")
        deps = [dependency(n) for n in parents(module)]
        return fingerprint([module, digest(src), digest(obj), deps])

    source = ROOT / (MODULE + ".lean")
    obj = build / (MODULE + ".olean")
    receipt = receipts / (MODULE + ".json")
    inputs = fingerprint([settings, digest(source), [dependency(n) for n in parents(MODULE)]])
    try:
        saved = json.loads(receipt.read_text(encoding="utf-8"))
    except (FileNotFoundError, ValueError):
        saved = None
    if not force and obj.is_file() and saved == {"inputs": inputs, "olean": digest(obj)}:
        print("Reusing", obj.name, "(SHA-256)", flush=True)
    else:
        print("Compiling", source.name, flush=True)
        receipt.write_text("null", encoding="utf-8")
        run_lean(lean, ["-o", obj, source], env, AUDIT / (MODULE + ".log"))
    return receipt, {"inputs": inputs, "olean": digest(obj)}


def verify(force):
    lean = shutil.which("lean")
    if not lean:
        raise ValueError("Lean was not found in the project environment.")
    AUDIT.mkdir(exist_ok=True)
    build = ROOT / ".lake" / "build" / "lib" / "lean"
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build), env.get("LEAN_PATH")]))
    names = endpoints(ROOT / (MODULE + ".lean"), REQUIRED)
    receipt, hashes = compile_module(lean, env, build, force)
    probe = AUDIT / "EssayTheoremsAudit.lean"
    namespace = names[0].rsplit(".", 1)[0]
    probe.write_text(
        f"import {MODULE}\n"
        + "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
        + f"namespace {namespace}\n"
        + "example (e : Elementary 0) : e.check emptyEnv = true ↔ e.eval emptyEnv := theorem1 e\n"
        + "example : ∃ f : ℕ → Bool, Primrec f ∧ ∀ k, f k = true ↔ "
        + "ComputabilityFoundation.YasuharaTruth.TrueSentenceCode k := theorem2\n"
        + "example : Complexity.Theorem3Claim Complexity.TapeMachine.model := theorem3\n"
        + "example : Complexity.Theorem4Claim Complexity.TapeMachine.model := theorem4\n"
        + f"end {namespace}\n",
        encoding="utf-8",
    )
    print(f"Auditing {len(names)} theorem types and axiom lists", flush=True)
    check_axioms(names, run_lean(lean, [probe], env, AUDIT / "axioms_and_types.log"))
    receipt.write_text(json.dumps(hashes), encoding="utf-8")
    print(f"Passed: {MODULE}, {len(names)} theorem axiom audits.")
    return 0


def main():
    args = sys.argv[1:]
    if args in (["--lake-worker"], ["--lake-worker", "--rebuild"]):
        return verify("--rebuild" in args)
    if args not in ([], ["--rebuild"]):
        raise ValueError("Usage: py verify_presburger_essay_theorems.py [--rebuild]")
    return subprocess.call(["lake", "env", sys.executable, str(Path(__file__).resolve()),
                            "--lake-worker", *args], cwd=ROOT)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
