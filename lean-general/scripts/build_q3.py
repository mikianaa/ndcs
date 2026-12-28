#!/usr/bin/env python3
"""Replay the Q(3) proof with strict Lean, no native evaluation or Mathlib."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse, hashlib, os, re, subprocess, sys

parser = argparse.ArgumentParser()
parser.add_argument("--jobs", type=int, default=3)
args = parser.parse_args()
if not 1 <= args.jobs <= 4:
    parser.error("--jobs must be between 1 and 4")
root = Path(__file__).resolve().parents[1]
repo = root.parent
build = root / ".q3-build"
build.mkdir(exist_ok=True)
files = {}
for line in (root / "Q3_SOURCES.sha256").read_text().splitlines():
    digest, path = line.split("  ", 1)
    p = repo / path
    if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source hash mismatch: {path}")
    mod = ".".join(p.relative_to(root).with_suffix("").parts)
    if mod in files or not mod.startswith("NDCSGeneral.Q3."):
        raise SystemExit(f"Invalid module: {mod}")
    files[mod] = p
target = "NDCSGeneral.Q3.Pass14.Final14"
if target not in files:
    raise SystemExit("Missing final theorem")
deps = {}
for m, p in files.items():
    src = p.read_text(encoding="utf-8")
    if re.search(r"^\s*(axiom|unsafe)\b|\b(sorry|admit|native_decide|sorryAx)\b", src, re.M):
        raise SystemExit(f"Forbidden proof shortcut: {m}")
    imports = {x for line in src.splitlines() if line.startswith("import ") for x in line.split()[1:]}
    unknown = imports - files.keys() - {"Std"}
    if unknown:
        raise SystemExit(f"Unlisted imports in {m}: {unknown}")
    deps[m] = imports & files.keys()

env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
flags = ["-j1", "-DElab.async=false", "-DwarningAsError=true", "-M2850",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
def check(mod):
    output = build.joinpath(*mod.split(".")).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(["lean", *flags, "-o", str(output), str(files[mod])],
                          cwd=root, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise RuntimeError(f"{mod} failed:\n{proc.stdout}")
    return mod

pending, done, running = set(files), set(), {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        for m in sorted(pending):
            if len(running) == args.jobs:
                break
            if deps[m] <= done:
                running[pool.submit(check, m)] = m
                pending.remove(m)
        if not running:
            raise SystemExit("Dependency cycle")
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for f in finished:
            running.pop(f)
            done.add(f.result())
        if len(done) % 50 == 0 or not pending and not running:
            print(f"Checked {len(done)}/{len(files)} modules", flush=True)

theorems = ["lastPure", "target", "finite", "indexed"]
audit = "import NDCSGeneral.Q3.Pass14.Final14\n" + "".join(
    f"#print axioms NDCSGeneral.Q3.Fourteen.{t}\n" for t in theorems)
result = subprocess.run(["lean", "--stdin", *flags], input=audit, env=env,
                        cwd=root, check=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, text=True)
print(result.stdout)
found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
for t in theorems:
    name = "NDCSGeneral.Q3.Fourteen." + t
    if name not in found:
        raise SystemExit(f"Missing axiom report: {name}")
    if set(x.strip() for x in found[name].split(",") if x.strip()) - {
            "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axioms: {name}: {found[name]}")
print("PASS: unconditional Q(3) and both adapters, standard axioms only.")
