"""Rebuild in a fresh directory, check the statement and replay the proof.
Run from the repository root with: lake env python3 verification/check.py
Uses Python 3.10+ and the standard library.
"""
from pathlib import Path
import concurrent.futures as futures
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
src = Path("Kuperberg")
modules = {p.stem: p for p in src.glob("*.lean")}
assert len(modules) == 24
imports = {}
checks = {}
for name, path in modules.items():
    body = path.read_text(encoding="utf-8")
    deps = re.findall(r"^import\s+([^\s]+)", body, re.M)
    assert deps and all(d == "Mathlib" or d.startswith("Kuperberg.") for d in deps), name
    imports[name] = {d.split(".")[1] for d in deps if d != "Mathlib"}
    checks[name] = len(re.findall(r"^#print axioms ", body, re.M))
targets = {"DirectionSeven.real_cutoff", "DirectionSeven.positive_liminf",
           "DirectionSeven.truncation", "audited_statement"}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd):
    res = subprocess.run(cmd, env=env, encoding="utf-8", errors="replace",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if res.returncode:
        raise RuntimeError(f"{cmd} failed ({res.returncode}):\n{res.stdout}")
    return res.stdout


def reports(s, n):
    pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s)
    if len(pairs) != n or 'sorryAx' in s:
        raise ValueError(f"Expected {n} axiom reports:\n{s}")
    for name, axioms in pairs:
        found = {x.strip() for x in axioms.split(",") if x.strip()}
        if not found <= allowed:
            raise ValueError(f"Check {name}: {found}")
    return {name for name, _ in pairs}


def build(name):
    out = (build_dir / modules[name]).with_suffix(".olean")
    log = run("lean", "-j2", "-DwarningAsError=true", "-o", str(out), str(modules[name]))
    reports(log, checks[name])
    return out


if not __debug__:
    raise SystemExit("Python optimization disables checks. Remove -O.")
with tempfile.TemporaryDirectory(prefix="lean-check-", dir=".") as folder:
    build_dir = Path(folder).resolve()
    (build_dir / "Kuperberg").mkdir()
    env = os.environ.copy()
    # Never take project oleans from a previous Lake build.
    old = env.get("LEAN_PATH", "").split(os.pathsep)
    deps = [p for p in old if p and Path(p).resolve() not in
            {ROOT, (ROOT / ".lake/build/lib/lean").resolve()}]
    env["LEAN_PATH"] = os.pathsep.join([str(build_dir)] + deps)
    print(run("lean", "--version").strip(), flush=True)
    done = {}
    jobs = int(os.environ.get("CHECK_JOBS", "1"))
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) != len(modules):
            ready = sorted(m for m in modules if m not in done and imports[m] <= done.keys())
            if not ready:
                raise RuntimeError("Unresolved or cyclic imports")
            for m, out in zip(ready, pool.map(build, ready)):
                done[m] = out
                print(f"{len(done)}/24  {m}  ({checks[m]} reports)", flush=True)
    assert sum(checks.values()) == 130
    run("lean", "-DwarningAsError=true", "-o", str(build_dir/"Kuperberg.olean"), "Kuperberg.lean")
    audit = run("lean", "-DwarningAsError=true", "verification/Statement.lean")
    assert reports(audit, 4) == targets, audit
    print(audit, flush=True)
    replay = run("lean", "--run", "verification/Replay.lean", *map(str, done.values()))
    print(replay.replace(str(build_dir), "<build>"), flush=True)
    for target in targets - {"audited_statement"}:
        assert f"Replayed {target}" in replay
    assert "648 local constants, 24 modules" in replay
    print("PASS: 24 modules, 130 reports, 4 interface checks, kernel replay.")
