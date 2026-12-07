"""Build the official Presburger formalization and audit it on the current host.

Windows: py audit_presburger.py
Ubuntu:  python3 audit_presburger.py
"""
from pathlib import Path
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import shutil
import platform
import subprocess
import sys
import tempfile

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent
AUDIT = ROOT / "audit_full"
PIN = "leanprover/lean4:v4.36.0"
CHALLENGE = "PresburgerEssayChallenge"
SOLUTION = "PresburgerEssayTheorems"
TARGETS = [f"YuTong.Presburger.Essay.theorem{i}" for i in range(1, 5)]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROBE = """
import Lean
open Lean
set_option maxRecDepth 32768
run_cmd do
  let env ← getEnv
  let wanted : List String := WANTED_MODULES
  let modules := env.header.moduleNames
  for m in wanted do
    unless modules.any (fun n => n.toString == m) do
      throwError "missing imported audit module {m}"
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let owner := modules[idx.toNat]!.toString
      if wanted.contains owner && !ci.isUnsafe && !ci.isPartial then
        let axioms ← collectAxioms n
        for a in axioms do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{owner}: {n} depends on forbidden axiom {a}"
        IO.println ("PBDECL " ++ (toJson #[owner, n.toString, String.intercalate "," (axioms.toList.map Name.toString)]).compress)
  IO.println "PB_MODULE_AUDIT_COMPLETE"
"""


def stamp():
    return datetime.now(timezone.utc).isoformat()


def sha(path):
    with path.open("rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
        return h.hexdigest()


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(data)
    try:
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def save(path, value):
    write(path, (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode())


def read(path):
    return json.loads(path.read_bytes())


@contextmanager
def locked():
    AUDIT.mkdir(exist_ok=True)
    with (AUDIT / "run.lock").open("a+b") as f:
        if f.tell() == 0:
            f.write(b"0")
            f.flush()
        f.seek(0)
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def live(label, args, env, log, quiet=False):
    print(label, flush=True)
    with log.open("wb") as f:
        proc = subprocess.Popen(list(map(str, args)), cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        try:
            with proc.stdout as stream:
                for b in stream:
                    f.write(b)
                    if not quiet and not b.startswith(b"PBDECL "):
                        print(b.decode("utf-8", "replace").rstrip(), flush=True)
            status = proc.wait()
        except BaseException:
            proc.kill()
            proc.wait()
            raise
    if status:
        if quiet:
            print(log.read_text(encoding="utf-8", errors="replace")[-3500:])
        raise subprocess.CalledProcessError(status, list(map(str,args)), stderr=f"{label} failed (exit {status}). Full log: {log}")


def modules():
    return sorted(p.stem for p in ROOT.glob("*.lean")
                  if p.stem not in {"Audit", "lakefile", CHALLENGE, SOLUTION}
                  and not p.stem.endswith("Cases"))


def input_hashes(names):
    inputs = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "dependency-revisions.json", "verify.py",
              "verify_presburger_essay_theorems.py", "presburger_comparator.json", SCRIPT.name]
    inputs.extend(name + ".lean" for name in [*names, CHALLENGE, SOLUTION])
    return {name: sha(ROOT / name) for name in inputs}


def inspect_modules(group, lean, env, run, start):
    probe = run / f"modules-{start:03}.lean"
    log = probe.with_suffix(".log")
    imports = "".join(f"import {n}\n" for n in group)
    probe.write_text(imports + PROBE.replace("WANTED_MODULES", json.dumps(group)), encoding="utf-8")
    live(f"Auditing modules {start} through {start + len(group) - 1}",
         [lean, probe], env, log, quiet=True)
    counts = dict.fromkeys(group, 0)
    seen = set()
    finished = False
    with log.open(encoding="utf-8") as stream:
        for line in stream:
            if line.startswith("PBDECL "):
                owner, name, axioms = json.loads(line[7:])
                if owner not in counts or name in seen or set(filter(None, axioms.split(","))) - AXIOMS:
                    raise ValueError(f"Invalid declaration report in {log}: {name}")
                seen.add(name)
                counts[owner] += 1
            elif line.strip() == "PB_MODULE_AUDIT_COMPLETE":
                finished = True
    if not finished:
        raise ValueError(f"Incomplete module audit: {log}")
    for name, count in counts.items():
        if not count and re.search(r"^(?:theorem|lemma|def|inductive|structure|axiom)\s",
                                   (ROOT / (name + ".lean")).read_text(encoding="utf-8-sig"), re.M):
            raise ValueError(f"Missing declaration reports for {name}")
    return counts


def perform(run, report, three_kernels=False):
    def phase(name):
        report["phase"] = name
        save(run / "result.json", report)

    phase("toolchain and inputs")
    if (ROOT / "lean-toolchain").read_text(encoding="utf-8-sig").strip() != PIN:
        raise ValueError(f"The official checkout must pin {PIN}.")
    cfg = ROOT / "presburger_comparator.json"
    config = read(cfg)
    expected = {"challenge_module": CHALLENGE, "solution_module": SOLUTION,
                "theorem_names": TARGETS, "permitted_axioms": sorted(AXIOMS)}
    if {**config, "permitted_axioms": sorted(config["permitted_axioms"])} != expected:
        raise ValueError("Unexpected Comparator configuration for the four official targets.")
    names = modules()
    if "Presburger" not in names:
        raise ValueError("Missing Presburger.lean.")
    report["module_inventory"] = names
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN", "LAKE"):
        env.pop(key, None)
    env.update(ELAN_TOOLCHAIN=PIN, PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
    def capture(args):
        return subprocess.check_output(args, cwd=ROOT, env=env, text=True).strip()
    prefix = Path(capture(["elan", "run", PIN, "lean", "--print-prefix"]))
    bindir = prefix / "bin"
    env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
    ext = ".exe" if os.name == "nt" else ""
    lean, lake = bindir / ("lean" + ext), bindir / ("lake" + ext)
    report["lean"] = capture([lean, "--version"])
    if not re.search(r"\bversion 4\.36\.0(?:,|\s|\))", report["lean"]):
        raise ValueError(f"Unexpected compiler: {report['lean']}")
    comparator_config = cfg
    if three_kernels:
        external = {
            "Lean paranoid": [str(bindir / "leanchecker-paranoid"), "--silent", "--from-export"],
            "nanoda": [str(bindir / "nanoda_bin")],
        }
        for name, command in external.items():
            if not os.path.isfile(command[0]) or not os.access(command[0], os.X_OK):
                raise ValueError(f"{name} executable is missing or unavailable: {command[0]}")
        comparator_config = run / "comparator.json"
        save(comparator_config, {**config, "external_kernels": external})
        report["comparator_config_sha256"] = sha(comparator_config)
    phase("locked dependencies")
    manifest_path = ROOT / "lake-manifest.json"
    revisions = read(ROOT / "dependency-revisions.json")
    if not manifest_path.is_file():
        live("Resolving the pinned dependencies", [lake, "update"], env, run / "dependencies.log")
    resolved = {p["name"]: p.get("rev") for p in read(manifest_path)["packages"]}
    if resolved != revisions:
        raise ValueError("Lake dependency revisions differ from dependency-revisions.json.")
    report["inputs_sha256"] = input_hashes(names)
    # Pick up the official checkout's axiom-output parser only after checking the toolchain.
    sys.path.insert(0, str(ROOT))
    import verify
    if set(verify.ALLOWED_AXIOMS) != AXIOMS:
        raise ValueError("Unexpected foundation axiom policy.")

    phase("full Lake build")
    live(f"Building {len(names)} proof modules and both essay modules",
         [lake, "build", *[f"+{name}:olean" for name in [*names, CHALLENGE, SOLUTION]]],
         env, run / "build.log")
    search = capture([lake, "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])"])
    lean_env = dict(env, LEAN_PATH=search)

    phase("foundation build and declaration audit")
    live("Checking foundation declarations", [sys.executable, ROOT / "verify.py", "--full-only"],
         env, run / "foundation.log")
    manifest = read(ROOT / "audit/manifest.json")
    checkpoints = manifest["checkpoints"]
    if len(checkpoints) < 94 or len(manifest["declarations"]) < 209:
        raise ValueError("The foundation inventory fell below 94 checkpoints or 209 declarations.")
    report["foundation_declarations"] = len(manifest["declarations"])
    shutil.copyfile(ROOT / "audit/axioms_and_types.log", run / "foundation-types-and-axioms.log")

    phase("foundation checkpoints")
    report["checkpoints"] = {}
    for i, entry in enumerate(checkpoints, 1):
        log = run / f"checkpoint-{i:03}.log"
        live(f"[{i}/{len(checkpoints)}] {entry['name']}", [lean, ROOT / entry["file"]],
             lean_env, log, quiet=True)
        verify.inspect_axiom_output(log.read_text(encoding="utf-8"), [entry["name"]])
        report["checkpoints"][entry["name"]] = log.name

    phase("module declaration and axiom audits")
    report["module_audits"] = {}
    for offset in range(0, len(names), 20):
        counts = inspect_modules(names[offset:offset + 20], lean, lean_env, run, offset + 1)
        report["module_audits"].update(counts)
        save(run / "result.json", report)

    phase("four essay theorem types and axioms")
    live("Auditing the four essay theorems",
         [sys.executable, ROOT / "verify_presburger_essay_theorems.py", "--rebuild"],
         env, run / "essay.log")
    essay_log = run / "essay-types-and-axioms.log"
    shutil.copyfile(ROOT / "audit_presburger_essay_theorems/axioms_and_types.log", essay_log)
    verify.inspect_axiom_output(essay_log.read_text(encoding="utf-8"), TARGETS)
    report["essay_audit"] = {"status": "passed", "targets": TARGETS, "log_sha256": sha(essay_log)}

    phase("Comparator")
    args = [lake, "comparator", "--config", comparator_config]
    if os.name == "nt":
        args.append("--inadvisably-no-sandbox")
    report.update(comparator_command=list(map(str, args)), sandbox=os.name != "nt",
                  permitted_axioms=sorted(AXIOMS))
    save(run / "result.json", report)
    label = "Comparing the four essay statements with " + ", ".join(report["kernels"])
    try:
        live(label, args, env, run / "comparator.log")
    except subprocess.CalledProcessError as exc:
        report["comparator_exit_code"] = exc.returncode
        raise
    report["comparator_exit_code"] = 0
    if three_kernels and sha(comparator_config) != report["comparator_config_sha256"]:
        raise ValueError("Comparator configuration changed during the audit.")
    for kernel in report["kernels"].values():
        kernel["status"] = "accepted"
    if names != modules() or report["inputs_sha256"] != input_hashes(names):
        raise ValueError("The project inputs changed during this run.")


def main():
    if sys.argv[1:] not in ([], ["--three-kernels"]):
        raise ValueError("Usage: audit_presburger.py [--three-kernels]")
    three_kernels = sys.argv[1:] == ["--three-kernels"]
    if three_kernels and sys.platform != "linux":
        raise ValueError("The three-kernel run requires the Linux audit environment.")
    kernels = ["Lean default", "Lean paranoid", "nanoda"] if three_kernels else ["Lean default"]
    with locked():
        run = Path(tempfile.mkdtemp(prefix=datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%SZ-"), dir=AUDIT))
        report = {"platform": platform.platform(), "machine": platform.machine(),
                  "started": stamp(), "status": "running", "kernels": {name: {"status": "pending"} for name in kernels}}
        record = run / "result.json"
        print("Verification record:", record, flush=True)
        try:
            perform(run, report, three_kernels)
            report.update(status="passed", phase="complete")
        except BaseException as exc:
            report.update(status="interrupted" if isinstance(exc, KeyboardInterrupt) else "failed",
                          error=str(exc))
            raise
        finally:
            report["ended"] = stamp()
            save(record, report)
        print("Passed: full build, foundation, module audits, four essay targets and Comparator.", flush=True)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(getattr(error, "stderr", None) or str(error))
