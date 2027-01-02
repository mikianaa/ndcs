# A counterexample to the gcd-two assertion for square-free covering systems

**Yu Hashimoto — 2 January 2027.** Computer-assisted construction and independent exact verification, not yet a peer-reviewed paper.

The assertion called Q(2) in this project is false. A finite family of **430** residue classes with pairwise distinct square-free moduli greater than one covers every integer, yet no intersecting pair has gcd exactly 2.

- [Explicit residues and moduli](counterexample.csv)
- [Standard-library Python certificate and verifier](verify.py)

## Reproduce

Run `python3 verification/q2/verify.py` from the repository root (do not use `-O`). The script reconstructs the 430 classes from the auxiliary CRT labels, verifies that the CSV matches, checks every pair of classes, and counts uncovered points by an exact recursive decomposition of the entire CRT product.

| Quantity | Value |
|---|---:|
| Distinct square-free moduli | 430 |
| Auxiliary labels | 427 |
| Auxiliary supports | 148 |
| Maximum labels per support | 3 |
| Common period | 200560490130 |
| Uncovered residues in a period | 0 |
| Pairs with gcd exactly 2 | 138 |
| Intersecting pairs with gcd exactly 2 | 0 |
| Intersecting pairs with gcd exactly 3 | 7737 |

## Mathematical certificate

The auxiliary cover uses the coordinates with primes 5, 7, 11, 13, 17, 19, 23, 29, 31. Each label specifies a residue at the coordinates in its nonempty support, leaving the others unrestricted. At most three labels use the same support. The exact computation proves that the 427 labels cover this entire Cartesian product; the verifier also checks the actual lifted covering below directly, independently of the claimed lift.

Start with (0\pmod2), (0\pmod3), (1\pmod6). Only the residue 5 modulo 6 remains. For each auxiliary support with product (m), lift its first, second and third labels (when present) to moduli (m,3m,6m), respectively. The first class is unrestricted on 2,3; the second additionally fixes residue 2 modulo 3; the third fixes residue 5 modulo 6. CRT determines each lifted residue uniquely. The three anchors together with the lift cover all integers.

All moduli divide the displayed square-free period (product of the eleven distinct primes from 2 to 31); the support and lift type determine the modulus uniquely. Every even modulus other than 2 is divisible by 6 and has an odd residue. Thus any pair of moduli with gcd 2 must include modulus 2 and its classes are disjoint by parity. This also follows from the verifier's pair-by-pair check.

The coverage verification is not sampling. At each CRT coordinate, the recursion branches over **every** residue, discards incompatible cylinders, and removes that coordinate from compatible cylinders. A residual state containing an unrestricted cylinder is fully covered; an empty family leaves the whole residual product uncovered. Summing the exact uncovered counts over disjoint slices proves coverage when the result is zero. Identical residual states are memoized without changing their multiplicities. Periodicity extends the result to all integers.

This is consistent with Q(3), since there are intersecting pairs with gcd 3. It does not produce a nearly disjoint covering system or an all-odd covering system.

## Critical square-free multiplicity at 5

Chunyin Zhao and Taiheng Zhou define `s_sf(r)` to be the minimum possible maximum modulus multiplicity in a finite covering of the integers by square-free moduli greater than one with all prime factors at least `r`. See §1.2 of their preprint, [*Independent Transversals and the Critical Multiplicity of Covering Systems*](https://github.com/Naszt/covering-system-papers/blob/4f888c7bdca2c089428f33b55f6ef13c140c1164/papers/independent-transversals-and-modulus-multiplicity/independent-transversals-and-modulus-multiplicity.tex), [DOI: 10.5281/zenodo.25775467](https://doi.org/10.5281/zenodo.25775467). The cited preprint is not known to be peer-reviewed; its asymptotic theorem is not needed for the argument below.

**Corollary.** **`s_sf(5) = 3`**.

**Upper bound:** The auxiliary CRT cover in this repository has 427 labels on 148 nonempty prime supports, all primes at least 5 and at most three labels per support. Unique prime factorization identifies each support with a square-free modulus; hence `s_sf(5) ≤ 3`.

**Lower bound:** Suppose a covering with those square-free moduli had multiplicity at most two. Start with the three anchor classes `0 mod 2`, `0 mod 3`, `1 mod 6`, leaving only `5 mod 6`. For each original modulus `m`, use its first class unchanged modulo `m`, and lift its second class (if present) by CRT to modulus `6m`, requiring residue 5 modulo 6. All new moduli are square-free, greater than one, and distinct, because `gcd(m,6) = 1`. The new family covers all integers: anchors cover the other five residues modulo 6, and on the remaining residue either the first or second class of the original cover supplies a lift. Each even class other than the anchor modulo 2 has odd residue and modulus divisible by 6, so there is no intersecting gcd-2 pair. The only possible gcd-3 pairs involve the anchor modulo 3 and a class with modulus divisible by 6, and these are disjoint modulo 3. This contradicts the [gcd-two-or-three theorem Q(3)](../../lean-general/NDCSGeneral/Q3/Pass14/Final14.lean). Thus the multiplicity is at least three.

This corollary is a finite-parameter result for the square-free restriction, not a solution of the general (prime-power allowed) critical multiplicity or the distinct odd-covering problem. The lower-bound argument uses the existing Lean-verified Q(3) theorem; the full corollary is given here as a mathematical reduction, not yet as a separately kernel-checked Lean theorem. No priority or peer-review claim is made.

## Related constructions

The use of a residual fiber modulo 6 and multiplier lifts has a close precedent in Zhao and Bi, [*A Distinct Covering System Avoiding Multiples of 4, 9 and 5*, Proposition 1](https://github.com/Naszt/covering-system-papers/blob/4f888c7bdca2c089428f33b55f6ef13c140c1164/papers/avoiding-multiples-4-9-5/avoiding-multiples-4-9-5.tex), added to their public repository on 30 December 2026 ([commit](https://github.com/Naszt/covering-system-papers/commit/4f888c7bdca2c089428f33b55f6ef13c140c1164)). Their construction uses the four multipliers 1, 2, 3, 6 and establishes an unrestricted critical-multiplicity bound at 7, allowing prime powers. The construction here instead uses 1, 3, 6, square-free moduli and the absence of intersecting gcd-2 pairs. We do not claim novelty for the residual-fiber lifting technique itself.

An earlier explicit odd covering of maximum multiplicity three is given in Filaseta's [Theorem 4](https://people.math.sc.edu/filaseta/papers/coverpap.pdf#page=13); that construction allows prime powers and the prime 3, so it does not establish the square-free critical multiplicity at 5 above.

## Provenance and verification status

The construction was obtained during an OpenAI Codex Astra 6.3 research run under Yu Hashimoto's direction. Independent checking identified a defective root fiber in the initial proposal; the label allocation was repaired, then checked by an adaptive CRT traversal and a separate fixed-order exact Python verifier. The published CSV and code use the repaired construction. The result has not been independently human-reviewed; no novelty or priority claim is made. The full counterexample theorem `Q2Counterexample.counterexample` passed the [kernel-only Lean 4.30.0 CI](https://github.com/mikianaa/ndcs/actions/runs/53293628638), with exactly `propext`, `Classical.choice`, and `Quot.sound`. There is no `native_decide` in the generated final proof. The original native-checker source is retained as an explicit generator template. To reconstruct and verify the kernel-only source:

```sh
python3 verification/q2/generate_kernel.py Q2CounterexampleKernel.lean
lean -j1 -DwarningAsError=true Q2CounterexampleKernel.lean
```

The generator constructs 292 residual-state proofs, and each transition is independently checked by the Lean kernel. The CI artifact includes the complete generated Lean source and axiom report.
