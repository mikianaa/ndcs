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

## Provenance and verification status

The construction was obtained during an OpenAI Codex Astra 6.3 research run under Yu Hashimoto's direction. Independent checking identified a defective root fiber in the initial proposal; the label allocation was repaired, then checked by an adaptive CRT traversal and a separate fixed-order exact Python verifier. The published CSV and code use the repaired construction. The result has not been independently human-reviewed; no novelty or priority claim is made. Lean formalization is in progress and is not yet claimed here.
