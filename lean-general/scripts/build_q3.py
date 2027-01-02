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
flags = ["-j1", "-DElab.async=false", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
# The original strict replay used 8500 MiB for these heavier modules.
heavy = {m for m in files if m.rsplit(".", 1)[-1] in {
    "OneCost", "TwoCost", "RankCheck2", "RankCheck3", "RankCheck4"}}

class MemoryLimit(RuntimeError):
    pass

def check(mod, limit):
    output = build.joinpath(*mod.split(".")).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(["lean", *flags, f"-M{limit}", "-o", str(output), str(files[mod])],
                          cwd=root, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        if limit < 8500 and "excessive memory consumption" in proc.stdout:
            raise MemoryLimit(f"{mod}: kernel memory limit at {limit} MiB")
        raise RuntimeError(f"{mod} failed:\n{proc.stdout}")
    return mod

pending, done, running = set(files), set(), {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        ready = sorted(m for m in pending if deps[m] <= done)
        heavy_ready = [m for m in ready if m in heavy]
        if heavy_ready:
            if not running:
                m = heavy_ready[0]
                print(f"Checking {m} alone with 8500 MiB", flush=True)
                running[pool.submit(check, m, 8500)] = m
                pending.remove(m)
        elif not any(m in heavy for m in running.values()):
            for m in ready:
                if len(running) == min(args.jobs, 3):
                    break
                running[pool.submit(check, m, 4096)] = m
                pending.remove(m)
        if not running:
            raise SystemExit("Dependency cycle")
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for f in finished:
            m = running.pop(f)
            try:
                done.add(f.result())
            except MemoryLimit as exc:
                print(f"{exc}; retrying alone with 8500 MiB", flush=True)
                heavy.add(m)
                pending.add(m)
        if len(done) % 50 == 0 or not pending and not running:
            print(f"Checked {len(done)}/{len(files)} modules", flush=True)

theorems = [f"NDCSGeneral.Q3.Fourteen.{t}" for t in ["lastPure", "target", "finite", "indexed"]]
theorems += [f"NDCSGeneral.Q3.Parity.{t}" for t in [
    "no_cover_of_H", "clean_implies_H", "squarefree_odd_no_cover",
    "H_not_clean", "noTwo_not_H", "H_target_iff",
    "parity_recoloring_noncoverage", "odd_squarefree_noncoverage"]]
audit = "import NDCSGeneral.Q3.Pass14.Final14\nimport NDCSGeneral.Q3.ParityRecoloringFinal\n" + "".join(
    f"#print axioms {t}\n" for t in theorems)
result = subprocess.run(["lean", "--stdin", *flags, "-M4096"], input=audit, env=env,
                        cwd=root, check=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, text=True)
print(result.stdout)
found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
for name in theorems:
    if name not in found:
        raise SystemExit(f"Missing axiom report: {name}")
    if set(x.strip() for x in found[name].split(",") if x.strip()) - {
            "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axioms: {name}: {found[name]}")
print("PASS: unconditional Q(3), parity recoloring, odd square-free corollary and adapters, standard axioms only.")
