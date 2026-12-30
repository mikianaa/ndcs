import NDCSGeneral.Q3.BlockLaw
import NDCSGeneral.Q3.DeepJoin
import NDCSGeneral.Q3.DeepFunds

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def result := Blocked.flat Blocked.meter128

theorem scanned : scan route seed = result := by
  rw [←Blocked.seed_flat,←Blocked.scan_flat]
  exact congrArg Blocked.flat Blocked.deep_scan

variable {A : LinearBill} {C : Curve} {Q : QuoteFn} {U : List Nat}
  {D : Book} {t m n : Nat}

theorem main_meter (h : Shape U) (fit : Fits C U) :
    weight * thin policy (fun p j _ => After.price C p j) route 0 1 ≤
      den policy route * value result.bins U ∧
    weight * growth policy route ≤ den policy route * result.st.cube := by
  obtain ⟨a,b⟩ := grid_total h
  rw [scanned,←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl] at a
  rw [scanned] at b
  rw [After.correct_price fit]
  exact ⟨a,b⟩

theorem knots (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k)) :
    ∀ n k, A n (knot k) ≤ curve C (knot k) := by
  intro n k
  by_cases e : k < 320
  · exact Nat.le_trans (ub _ (convex_knot k) n) (cap k e)
  have z := b.times n 0 id
  simp only [Nat.zero_mul] at z
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _))
  apply b.mono
  intro x l; unfold knot; omega

theorem discount_bound (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : validBook D t m (segment 23 n) []) :
    den policy route * receipts Q C D t (segment 23 n) ≤
      weight * thin policy (slack A C) route 0 1 := by
  have u := receipts_le b (knots b ub cap) ub ok (strip (23+n) (262121-n))
  rw [←strip_segment (b := 23) (n := n) (by omega),←strip_add,Nat.add_sub_of_le le,den,Nat.one_mul] at u
  unfold route
  rw [strip_segment (b := 23) (n := n) (by omega)] at u
  exact u

theorem algebra {d w a y f g c r z l : Nat} (base : w*(a+y) ≤ d*z)
    (disc : d*l ≤ w*y) (cube : w*g ≤ d*c) (pos : 0 < d)
    (low : w*(d*f) ≤ w*a+r*g) :
    w*(w*f+l) ≤ w*z+r*c := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have j := Nat.mul_le_mul_left w base
  have e := Nat.mul_le_mul_left w disc
  have k := Nat.mul_le_mul_left r cube
  have i := Nat.mul_le_mul_left w low
  grind

theorem normal (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : validBook D t m (segment 23 n) [])
    (h : Shape U) (fit : Fits C U) (M f : Nat)
    (low : den policy (route++strip 262144 M)*f ≤
      thin policy (fun p j n => A n (After.scaleAt p j)) (route++strip 262144 M) 0 1) :
    weight * (weight*f + receipts Q C D t (segment 23 n)) ≤
      weight * value result.bins U + rate 0 * moment3 C * result.st.cube := by
  let F : Score := fun p j n => A n (After.scaleAt p j)
  have major := knots b ub cap
  have eq : thin policy (fun p j _ => After.price C p j) route 0 1 =
      thin policy F route 0 1 + thin policy (slack A C) route 0 1 := by
    rw [←thin_plus]
    congr 1
    funext p j n
    exact (Nat.add_sub_of_le (cap_from_knots b C major p j n)).symm
  obtain ⟨upper,cube⟩ := main_meter h fit
  rw [eq] at upper
  have vr : valid policy route := valid_policy _ _
  apply algebra upper (discount_bound b ub cap le ok) cube (den_pos vr)
  apply Nat.le_of_mul_le_mul_right _ (den_pos (valid_policy 262144 M))
  have z := extend_limit vr (limit_policy M) F C (cap_from_knots b C major)
  rw [den_append] at low
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left weight low) z)

end NDCSGeneral.Q3.Deep
