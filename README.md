# Nearly disjoint covering systems (NDCS): nonexistence for square-free moduli

**Yu Hashimoto** · Mathematical research in covering congruences, number theory and formal verification

## Abstract and main result

A nearly disjoint covering system (NDCS) is a finite covering of the integers by residue classes with distinct moduli greater than one, such that classes with noncoprime moduli never intersect. The existence problem was posed in [*Nearly disjoint covering systems* (1988)](https://combinatorica.hu/~p_erdos/1988-18.pdf) by Marc Berger, Paul Erdős, Alexander Felzenbaum and Aviezri Fraenkel.

**Square-free NDCS nonexistence:** no nearly disjoint covering system with square-free moduli exists. More precisely, **Q(3)** states that every finite covering system with pairwise distinct square-free moduli greater than one contains two intersecting residue classes whose greatest common divisor (gcd) of the moduli is exactly 2 or 3. This stronger result is formalized in Lean 4 and verified by CI. It resolves the square-free case of the 1988 existence question, not the unrestricted problem.

The repository also contains a separate, computer-assisted preprint on exponent compression, which has not yet been independently reviewed and is only partially formalized. The stronger gcd=2 assertion (Q(2)) is false: see the explicit [430-class counterexample](verification/q2/README.md), verified by exact CRT computation. The unrestricted NDCS question remains open.

**Keywords:** nearly disjoint covering systems; covering systems of congruences; distinct (incongruent) covering systems; squarefree moduli; residue classes; Chinese remainder theorem (CRT); gcd intersection theorem; Erdős covering problems; distortion method; Lean 4; Mathlib; computer-assisted proof.

**日本語:** 平方自由な相異なる法をもつ被覆系には、法の最大公約数が 2 または 3 で交わる合同類が必ず存在する（Q(3)）。従って平方自由な nearly disjoint covering system は存在しない。Q(2)（gcd がちょうど 2 となる交差の存在）は430合同類の反例により偽。一般の非平方自由の場合は未解決。

## Q(3): square-free gcd-two-or-three intersection

**Theorem.** Let \(D\) be a finite set of pairwise distinct square-free integers greater than 1, and suppose residue classes \(a_d \pmod d\), \(d\in D\), cover \(\mathbb Z\). Then distinct \(d,e\in D\) satisfy \(\gcd(d,e)\in\{2,3\}\) and the corresponding classes intersect.

This strengthens square-free NDCS nonexistence. It does **not** claim that the gcd is necessarily 2, nor does it remove the square-free hypothesis. Q(2) is refuted by the construction below. The nonsquarefree extension remains open in this project.

- [Lean proof (standalone)](lean-general/NDCSGeneral/Q3/Pass14/Final14.lean): `NDCSGeneral.Q3.Fourteen.target`, `finite`, `indexed`.
- [Mathlib adapter](lean-general/NDCSGeneral/Q3Adapter.lean): `NDCS.gcd_two_or_three`.
- [Strict CI verification](https://github.com/mikianaa/ndcs-exponent-compression/actions/runs/52282411968): completed successfully at `5d8050442dfe1d3871e7ce2cc4893f82e4df0b43`; 1,782 standalone modules replayed, standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). No independent human review is claimed.

Reproduce the standalone proof (Lean 4.30.0):

```sh
cd lean-general
python3 scripts/build_q3.py --jobs 3
```

See [`lean-general/README.md`](lean-general/README.md) for both the Q(3) and related weak-squarefree results. The Q(3) proof was developed with AI assistance. Unfinished alternative proofs are not included.

## Parity recoloring: a strict intermediate nonexistence condition

Consider a finite family of distinct square-free moduli greater than one and suppose no intersecting pair has gcd exactly 2. Choose a parity not covered by a modulus-2 class. Keep every odd modulus and every even class on this parity; project each surviving modulus to its odd core (remove the factor 2 when present), retaining the residue on that core.

Form the graph whose vertices are the projected occurrences, and whose edges join intersecting classes having core gcd exactly 3. Let (H) require that for some such parity:

1. If a core modulus occurs twice, at most one of its two occurrences is incident to an edge.
2. Every edge-incident occurrence has a nontrivial gcd with every duplicated core modulus.

**Theorem.** No such family satisfying (H) covers the integers. The proof recolors edge-incident occurrences as even moduli and uses exactly one even lift of every duplicated core. Together with one modulus-2 class on the opposite parity, this would produce a square-free covering violating Q(3). All chosen even cores share prime factors pairwise.

The Q(3) nonintersection hypothesis implies (H), which in turn implies the Q(2) nonintersection hypothesis. Both inclusions are strict on finite square-free families, as shown by explicit Lean examples. Every distinct square-free odd family satisfies (H), giving a new deduction of the [known square-free odd covering nonexistence theorem of Balister–Bollobás–Morris–Sahasrabudhe–Tiba](https://arxiv.org/abs/1901.11465). As universal nonexistence theorems, the Q(3) assertion and the (H) assertion are logically equivalent by the recoloring reduction.

- [Definitions and reduction](lean-general/NDCSGeneral/Q3/ParityRecoloring.lean), including the strictness examples and logical equivalence.
- [Unconditional theorem and odd corollary](lean-general/NDCSGeneral/Q3/ParityRecoloringFinal.lean): `NDCSGeneral.Q3.Parity.parity_recoloring_noncoverage`, `odd_squarefree_noncoverage`.
- Developed with AI assistance, not independently peer-reviewed. The standalone Q(3) replay includes these two modules and checks all associated theorem axioms.

## Counterexample to Q(2): the gcd-two assertion

On 2 January 2027, an explicit covering of the integers by 430 pairwise distinct square-free moduli was verified. No intersecting pair has gcd exactly 2. This refutes Q(2) while remaining consistent with Q(3).

- [Construction, certificate and verification](verification/q2/README.md)
- [All 430 residue-modulus pairs](verification/q2/counterexample.csv)
- Exact reproducible verification: `python3 verification/q2/verify.py` (standard library only).

The counterexample has been independently checked with two exact CRT enumerators; the Lean native-checker proof has passed on a verification branch, with the additional compiler axiom disclosed. Kernel-only verification and independent human review are pending. The same construction and Q(3) give the exact square-free [critical multiplicity `s_sf(5) = 3`](verification/q2/README.md#critical-square-free-multiplicity-at-5).

## Exponent compression in nearly disjoint covering systems

**Yu Hashimoto** · **Preprint v1 · 20 December 2026** · [Paper (PDF)](paper/NDCS-prime-power-compression.pdf) · [LaTeX source](paper/main.tex) · [日本語の証明ノート](docs/GENERAL_17_JA.md)

In 1988 Berger, Erdős, Felzenbaum and Fraenkel asked whether the integers can be covered by finitely many residue classes with distinct moduli greater than one, where two classes may meet only if their moduli are coprime. Such a cover is a *nearly disjoint covering system* (NDCS).

**Main consequence.** There is no NDCS whose moduli are all square-free. This includes systems with least modulus 2 or 3. Equivalently, in every covering of the integers by distinct square-free moduli greater than one, some two classes with non-coprime moduli intersect.

The paper proves a more general sufficient condition. It excludes an NDCS whenever the moduli have exponent at most one at each of 2, 3, 5, 7, 11 and 13. Exponents at larger primes are unrestricted. An exponent compression lemma extends this to certain repeated prime powers.

> **Status.** This is a computer-assisted proof that has **not yet been independently reviewed**. The finite computations are reproducible with the standard library of Python. The Lean formalization in [`lean/`](lean/) covers the definitions and the logical reductions, not yet the analytic core. See [Formalization status](#formalization-status) for the exponent-compression project only.

## How the argument fits together

1. **Lemma 3** restricts a prime-power coordinate to one lift of each first digit. A bound on repeated positive exponents keeps the surviving moduli distinct.
2. **Theorem 4** excludes an NDCS whenever the moduli have exponent at most one at the first six primes. Sections 3–8 give the case analysis, a distortion comparison and certified finite sums.
3. **Theorem 1** applies the lemma in a suitable order and then Theorem 4. **Corollary 2** follows because every compression cost vanishes for square-free moduli.

## Reproduce the computations

Use Python 3.12 or later with assertions enabled. Only the standard library is needed. The script works in a temporary directory and compares the results with the stored certificates exactly.

```sh
cd verification
python experiments/reproduce.py
```

It takes about one to two minutes. Expected results:

| Check | Expected result |
| --- | --- |
| [Exponent compression](verification/experiments/check_compression.py) | 360 of the 720 orders work for the example in Section 2 |
| [Main calculation](verification/experiments/verify_general.py) | [36 upper bounds](verification/results/general17_certificate.json), largest 0.998817789 rounded up |
| [Numerical audit](verification/experiments/audit_general.py) | [All 36 values](verification/results/general17_audit.json) agree within 0.000001 using different arithmetic |
| [Boundary test](verification/experiments/probe_general13.py) | Three bounds exceed one if arbitrary powers are allowed from 13. This is inconclusive |
| [Literature examples](verification/experiments/check_literature_examples.py) | An example from the literature leaves 110 of 315 residues uncovered |

The certificates store integer numerators with a common scale. The margin below one bounds a probability in a distorted measure. It is not a lower bound for the natural density of uncovered integers.

The primary and audit programs share the case classification. Their agreement checks the numerical estimates, not the case analysis.

## Formalization status

The Lean 4 project in [`lean/`](lean/) uses Mathlib. Build it with `lake build` inside that folder.

| Part of the paper | Lean status |
| --- | --- |
| Definitions of ND, covering and NDCS | Formalized |
| Two classes meet iff residues agree modulo the gcd | Proved |
| ND restated as incongruence modulo the gcd | Proved |
| Corollary 2 from Theorem 4 | Proved, with Theorem 4 as an explicit hypothesis |
| Lemma 3 and Theorem 1 | Not yet formalized |
| Theorem 4: case analysis, distortion comparison, certified sums | Not formalized |

No statement of the paper is assumed as an `axiom`. Theorem 4 appears only as a named hypothesis `SixPrimeTheorem` in the statements that depend on it.

## Repository layout

```
paper/          LaTeX source and PDF
verification/   Python programs and stored certificates
lean/           Exponent-compression Lean 4 formalization (Mathlib)
lean-general/   Square-free intersection theorems and Q(3) Lean proof
docs/           Japanese proof note and further reading
hexagon/        Submission metadata for the Hexagon repository
```

## How to cite

See [CITATION.cff](CITATION.cff).

## AI assistance

All proofs, the verification programs and the manuscript were produced by **OpenAI Codex Astra 6.3**, an AI system. Yu Hashimoto directed the work and is responsible for its publication. The Lean formalization and this repository were prepared with Claude (Anthropic). The case analysis and its translation into the computation require independent review. No priority claim is made.

## License

Code and the Lean formalization: MIT, see [LICENSE](LICENSE). The paper text and figures: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
