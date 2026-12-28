import NDCSGeneral.Q3.DeepLaw

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 2500000

/-- Evaluate a nonnegative mixture of hinge knots. -/
def mixture (R : Curve) : ShapeFn := fun x => curve R (fun k => knot k x)

theorem mixture_convex (R : Curve) : ConvexShape (mixture R) := by
  intro x y z e
  induction R with
  | nil => exact Nat.le_refl _
  | cons v R ih =>
    obtain ⟨k,a⟩ := v
    have l := Nat.mul_le_mul_left a (convex_knot k x y z e)
    simp only [mixture,curve,Nat.mul_add,Nat.mul_left_comm 2 a] at ih l ⊢
    omega

variable {A : LinearBill} {M : Nat} {C : Curve} {Q : QuoteFn}

theorem mixture_linear (b : Positive A M) (R : Curve) (n : Nat) :
    A n (mixture R) = curve R (fun k => A n (knot k)) := by
  induction R with
  | nil => simpa only [Nat.zero_mul] using b.times n 0 id
  | cons v R ih =>
    obtain ⟨k,a⟩ := v
    change A n (fun x => a*knot k x + mixture R x) = _ + _
    rw [b.plus,b.times,ih]

theorem interchange (C R : Curve) :
    curve C (mixture R) = curve R (fun k => curve C (knot k)) := by
  induction R with
  | nil =>
    induction C with
    | nil => rfl
    | cons x C ih =>
      obtain ⟨i,u⟩ := x
      change u*mixture [] i + curve C (mixture []) = 0
      rw [ih]; simp [mixture,curve]
  | cons v R ih =>
    obtain ⟨k,a⟩ := v
    have h := curve_linear C (knot k) (mixture R) a 1
    simp only [Nat.one_mul,ih] at h
    exact h

def deficit (A : LinearBill) (C : Curve) (n k : Nat) :=
  curve C (knot k) - A n (knot k)

theorem balance (b : Positive A M) (cap : ∀ n k, A n (knot k) ≤ curve C (knot k))
    (R : Curve) (n : Nat) :
    A n (mixture R) + curve R (deficit A C n) = curve C (mixture R) := by
  rw [mixture_linear b,interchange]
  induction R with
  | nil => rfl
  | cons v R ih =>
    obtain ⟨k,a⟩ := v
    have e := congrArg (a*·) (Nat.add_sub_of_le (cap n k))
    simp only [curve,deficit,Nat.mul_add] at e ih ⊢
    omega

/-- A single row may contribute to several shared shapes. These shares
are in units of 1/weight, after dividing out the ordinary history. -/
abbrev Shares := List (Curve × Nat)
def spend (D : Shares) (f : ShapeFn) :=
  tally D fun x => x.2 * curve x.1 f
def rebate (Q : QuoteFn) (C : Curve) (D : Shares) :=
  tally D fun x => x.2 * (curve C (mixture x.1) - Q (mixture x.1))

theorem rebate_le (b : Positive A M) (cap : ∀ n k, A n (knot k) ≤ curve C (knot k))
    (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g) (D : Shares) (n : Nat) :
    rebate Q C D ≤ spend D (deficit A C n) := by
  apply tally_le
  intro x _
  apply Nat.mul_le_mul_left
  rw [←balance b cap _ n]
  have := ub _ (mixture_convex x.1) n
  omega

def interp (p j : Nat) (f : ShapeFn) :=
  let e := 2*2^j
  let k := policy p/e
  (e-policy p%e)*f k + policy p%e*f (k+1)

theorem slack_eq (b : Positive A M) (cap : ∀ n k, A n (knot k) ≤ curve C (knot k))
    (p j n : Nat) :
    interp p j (deficit A C n) = slack A C p j n := by
  let e := 2*2^j
  let i := policy p/e
  let z := policy p%e
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : After.scaleAt p j = fun x => (e-z)*knot i x + z*knot (i+1) x :=
    funext (interpolated e (policy p) he)
  have a := congrArg ((e-z)*·) (Nat.add_sub_of_le (cap n i))
  have c := congrArg (z*·) (Nat.add_sub_of_le (cap n (i+1)))
  simp only [Nat.mul_add] at a c
  rw [slack,After.price,eq,b.plus,b.times,b.times,curve_linear]
  change (e-z)*(curve C (knot i)-A n (knot i)) +
    z*(curve C (knot (i+1))-A n (knot (i+1))) = _
  omega

end NDCSGeneral.Q3.Deep
