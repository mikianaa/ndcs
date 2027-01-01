# Q(3) on product boxes (verification branch; full CI pending)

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

## Verification status

- ProductBoxReduction.lean: both transfer theorems checked with Lean 4.30.0,
  strict warning/implicit flags and seven existing dependency modules.
  Standard axioms only (propositional extensionality, choice, quotient soundness).
- ProductBoxTheorem.lean: links the transfer to the existing Fourteen.target.
  The full 1784-module replay including this linking file is still pending.
  The original 1782-module public proof sources are unchanged.

The original Q(3) build can be extended by running
`cd lean-general && python3 scripts/build_q3.py --jobs 1` using Lean 4.30.0.
The build includes manifest verification and axiom checks of all eight
public-facing declarations.
