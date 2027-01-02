#!/usr/bin/env python3
"""Generate the kernel-only Q(2) counterexample proof from the verified CSV.

Every residual state is shared as a named theorem. Every transition is checked
by Lean's definitional equality; the native_decide coverage lemma is replaced.
The generated proof is a verification candidate until CI passes.
"""
from pathlib import Path
import csv
import sys

HERE = Path(__file__).resolve().parent
P = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
with (HERE / "counterexample.csv").open() as f:
    classes = [(int(r["residue"]), int(r["modulus"])) for r in csv.DictReader(f)]
assert len(classes) == 430
rows = tuple(tuple(a % p if m % p == 0 else -1 for p in P) for a,m in classes)
states = []
memo = {}
def visit(cs, i):
    if any(all(x < 0 for x in a) for a in cs):
        return None
    key = i, cs
    if key in memo:
        return memo[key]
    assert i < len(P), "uncovered CRT point"
    children = [visit(tuple(a[1:] for a in cs if a[0] < 0 or a[0] == v), i + 1)
                for v in range(P[i])]
    j = len(states)
    states.append((j,i,cs,children))
    memo[key] = j
    return j
root = visit(rows, 0)
assert root is not None

def llist(a):
    return "[" + ",".join(map(str,a)) + "]"
def cube(row):
    return llist("none" if x < 0 else f"some {x}" for x in row)

out = ["""
theorem check_node (p : Nat) (ps : List Nat) (cs : List Cube)
    (h : ∀ x, x < p → check ps (restrict x cs) = true) :
    check (p :: ps) cs = true := by
  simp only [check]
  split
  · rfl
  · rw [List.all_eq_true]
    intro d hd
    rw [List.mem_eraseDups] at hd
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hd
    rw [← he]
    exact h x (List.mem_range.mp hx)

"""]
for j,i,cs,children in states:
    out.append(f"def state{j} : List Cube := [\n" +
               ",\n".join("  " + cube(a) for a in cs) + "\n]\n")
    out.append(f"theorem state{j}_ok : check {llist(P[i:])} state{j} = true := by\n"
               "  apply check_node\n  intro x hx\n  have cases_x : " +
               " ∨ ".join(f"x = {v}" for v in range(P[i])) + " := by omega\n"
               "  rcases cases_x with " + " | ".join("rfl" for _ in range(P[i])) + "\n")
    for v,c in enumerate(children):
        if c is None:
            out.append("  · rfl\n")
        else:
            out.append(f"  · have h : restrict {v} state{j} = state{c} := rfl\n"
                       f"    rw [h]\n    exact state{c}_ok\n")
    out.append("\n")
out.append(f"""theorem check_certificate : check primes rows = true := by
  have h : rows = state{root} := rfl
  rw [h]
  exact state{root}_ok
""")
native = (HERE / "Q2CounterexampleNative.lean").read_text()
target = "theorem check_certificate : check primes rows = true := by native_decide"
assert native.count(target) == 1
result = native.replace(target, "".join(out))
assert "native_decide" not in result
dest = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "Q2CounterexampleKernel.lean"
dest.write_text(result)
print(f"Generated {len(states)} residual states, {len(result)} characters")
