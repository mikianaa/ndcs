# Q(3) on product boxes (verified branch)

Let P be a finite set of primes and let X_p be a set containing at least p
distinct elements for each p in P. For a finite collection of nonempty supports
S_i contained in P, choose one value in each coordinate belonging to S_i,
defining a cylinder B_i. Assume the supports are pairwise distinct.

**Product-box statement.** If the cylinders cover the product of the X_p, then
two distinct cylinders intersect, and their supports intersect in exactly the
singleton {2} or {3}.

Proof: choose an injection from Fin p into X_p for each p. Restrict to that
prime-sized subbox, discarding cylinders whose fixed values do not all lie
in the subbox. By CRT, nonempty restricted cylinders correspond to residue
classes modulo the square-free products of their supports. Distinct supports
give distinct moduli. The existing Q(3) theorem produces two intersecting
classes with gcd 2 or 3, hence exactly the stated common support. Mapping
the common integer back to the product gives an intersection in the original
box. In the other direction the square-free residue-class cover gives a
prime-coordinate product-box cover by CRT, and the singleton common support
forces gcd 2 or 3; equality of the shared digit lifts to a common integer.

No group structure on X_p, finiteness of individual X_p, or exact equality
of alphabet sizes is required. Nonempty supports and uniqueness of supports
are essential hypotheses of this interface. This statement does not resolve
Q(2), the arbitrary non-square-free-modulus case, or mixed exponent levels.

## Relation to earlier work

The product-box viewpoint comes from M. A. Berger, P. Erdős, A. Felzenbaum,
and A. S. Fraenkel, [Nearly Disjoint Covering Systems](https://www.renyi.hu/~p_erdos/1988-18.pdf),
*Ars Combinatoria* 25B (1988), pp. 231–246. Section 1 (Lemma I) treats cell
intersections, and Lemma VII identifies cosets with cells using prime-power
digits. Their cell index records free coordinates; our support records fixed
coordinates and is its complement in the square-free setting. The product-box
statement above is a CRT-equivalent formulation of the square-free Q(3)
strengthening, not a new lattice-box framework.

## Verification status

- ProductBoxReduction.lean: both transfer theorems checked with Lean 4.30.0,
  strict warning/implicit flags and seven existing dependency modules.
  Standard axioms only (propositional extensionality, choice, quotient soundness).
- ProductBoxTheorem.lean: links the transfer to the existing Fourteen.target.
  The [full CI replay](https://github.com/mikianaa/ndcs/actions/runs/53132576598)
  succeeded on 2 January 2027 (JST), at commit
  [8422ec11d46b](https://github.com/mikianaa/ndcs/commit/8422ec11d46b14ae0430dcbc13c53e9a2d90e75b).
  All 1784 modules were checked. All eight audited declarations, including
  `ProductBox.product_box` and `ProductBox.indexed_via_product_box`, depend only
  on `propext`, `Classical.choice`, and `Quot.sound`. The Mathlib adapter
  `NDCS.gcd_two_or_three` also passed. The original 1782-module public proof
  sources are unchanged. Verification is of the linked commit; this branch
  has not been merged into main.

The original Q(3) build can be extended by running
`cd lean-general && python3 scripts/build_q3.py --jobs 1` using Lean 4.30.0.
The build includes manifest verification and axiom checks of all eight
public-facing declarations.
