# Nearly disjoint covering systems (NDCS): nonexistence for square-free moduli

**Yu Hashimoto** · Mathematical research in covering congruences, number theory and formal verification

## Abstract and main result

A nearly disjoint covering system (NDCS) is a finite covering of the integers by residue classes with distinct moduli greater than one, such that classes with noncoprime moduli never intersect. The existence problem was posed in [*Nearly disjoint covering systems* (1988)](https://combinatorica.hu/~p_erdos/1988-18.pdf) by Marc Berger, Paul Erdős, Alexander Felzenbaum and Aviezri Fraenkel.

**Square-free NDCS nonexistence:** no nearly disjoint covering system with square-free moduli exists. More precisely, **Q(3)** states that every finite covering system with pairwise distinct square-free moduli greater than one contains two intersecting residue classes whose greatest common divisor (gcd) of the moduli is exactly 2 or 3. This stronger result is formalized in Lean 4 and verified by CI. It resolves the square-free case of the 1988 existence question, not the unrestricted problem.

The stronger gcd=2 assertion (Q(2)) is false: see the explicit [430-class counterexample](verification/q2/README.md), verified by exact CRT computation. The unrestricted NDCS question remains open.

**Keywords:** nearly disjoint covering systems; covering systems of congruences; distinct (incongruent) covering systems; squarefree moduli; residue classes; Chinese remainder theorem (CRT); gcd intersection theorem; Erdős covering problems; distortion method; Lean 4; Mathlib; computer-assisted proof.

**日本語:** 平方自由な相異なる法をもつ被覆系には、法の最大公約数が 2 または 3 で交わる合同類が必ず存在する（Q(3)）。従って平方自由な nearly disjoint covering system は存在しない。Q(2)（gcd がちょうど 2 となる交差の存在）は430合同類の反例により偽。一般の非平方自由の場合は未解決。

## Q(3): square-free gcd-two-or-three intersection

**Theorem.** Let \(D\) be a finite set of pairwise distinct square-free integers greater than 1, and suppose residue classes \(a_d \pmod d\), \(d\in D\), cover \(\mathbb Z\). Then distinct \(d,e\in D\) satisfy \(\gcd(d,e)\in\{2,3\}\) and the corresponding classes intersect.

This strengthens square-free NDCS nonexistence. It does **not** claim that the gcd is necessarily 2, nor does it remove the square-free hypothesis. Q(2) is refuted by the construction below. The nonsquarefree extension remains open in this project.

- [Lean proof (standalone)](lean-general/NDCSGeneral/Q3/Pass14/Final14.lean): `NDCSGeneral.Q3.Fourteen.target`, `finite`, `indexed`.
- [Mathlib adapter](lean-general/NDCSGeneral/Q3Adapter.lean): `NDCS.gcd_two_or_three`.
- [Strict CI verification](https://github.com/mikianaa/ndcs/actions/runs/52282411968): completed successfully at `5d8050442dfe1d3871e7ce2cc4893f82e4df0b43`; 1,782 standalone modules replayed, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). No independent human review is claimed.

Reproduce the standalone proof (Lean 4.30.0):

```sh
cd lean-general
python3 scripts/build_q3.py --jobs 3
```

See [`lean-general/README.md`](lean-general/README.md) for both the Q(3) and related weak-squarefree results. The Q(3) proof was developed with AI assistance. Unfinished alternative proofs are not included.

## Counterexample to Q(2): the gcd-two assertion

On 2 January 2027, an explicit covering of the integers by 430 pairwise distinct square-free moduli was verified. No intersecting pair has gcd exactly 2. This refutes Q(2) while remaining consistent with Q(3).

- [Construction, certificate and verification](verification/q2/README.md)
- [All 430 residue-modulus pairs](verification/q2/counterexample.csv)
- Exact reproducible verification: `python3 verification/q2/verify.py` (standard library only).

The counterexample has been independently checked with two exact CRT enumerators. Lean formalization and independent human review are pending.

## Repository layout

- `lean-general/`: current Lean 4 proofs, adapters and replay instructions.
- `verification/q2/`: explicit counterexample and exact verification code.
- Historical sources and proof artifacts are retained for reproducibility; the earlier exponent-compression preprint is no longer presented as a current result.

## Citation

See [CITATION.cff](CITATION.cff) and the archived Lean-verified Q(3) software release, [DOI: 10.5281/zenodo.25866858](https://doi.org/10.5281/zenodo.25866858).

## AI assistance and verification

The research and verification code were developed with OpenAI Codex Astra and Claude under Yu Hashimoto's direction. Formal verification is not peer review; independent human review remains needed. No priority claim is made.

## License

Code and Lean formalization: MIT, see [LICENSE](LICENSE). Historical paper text and figures: CC BY 4.0.
