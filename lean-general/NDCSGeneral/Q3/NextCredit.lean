import NDCSGeneral.Q3.NextLaw
import NDCSGeneral.Q3.NextPrefix

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

theorem measured {U : List Nat} {C : Curve} (h : Deep.Shape U) (fit : Fits C U) :
    weight * thin policy (fun p j _ => price C p j) route 0 1 ≤
      den policy route * value (scan route Deep.seed).bins U ∧
    weight * growth policy route ≤ den policy route * (scan route Deep.seed).st.cube := by
  obtain ⟨a,b⟩ := grid_total h
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl] at a
  rw [correct_price fit]
  exact ⟨a,b⟩

def slack (A : LinearBill) (C : Curve) : Score := fun p j n =>
  price C p j - A n (scaleAt p j)

theorem credit_same (A : LinearBill) (C : Curve) (X : Trials) (l : ∀ p ∈ X, p ≤ 262144) :
    den policy X = den After.policy X ∧
    ∀ j d, thin policy (slack A C) X j d = thin After.policy (After.slack A C) X j d := by
  induction X with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons p X ih =>
    obtain ⟨a,b⟩ := ih (fun _ t => l _ (List.mem_cons_of_mem _ t))
    have eq : policy p = After.policy p := if_pos (l p (by simp))
    refine ⟨by rw [den,den,eq,a],?_⟩
    intro j d
    rw [thin,thin,a,b,b,b,eq]
    simp only [slack,After.slack,price,After.price,scaleAt,After.scaleAt,eq]

variable {A : LinearBill} {C : Curve} {Q : QuoteFn} {U : List Nat}
  {D : Deep.Book} {t m n : Nat}

theorem discount (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : Deep.validBook D t m (segment 23 n) []) :
    den policy route * Deep.receipts Q C D t (segment 23 n) ≤
      weight * thin policy (slack A C) route 0 1 := by
  obtain ⟨u,v⟩ := credit_same A C Deep.route (fun p h => (strip_mem.mp h).2.1)
  have k := Deep.discount_bound b ub cap le ok
  rw [←u,←v] at k
  rw [split_route,den_append,Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ k)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (thin_keep ..)

theorem cap_from_knots {M : Nat} (pos : Positive A M) (C : Curve)
    (le : ∀ n k, A n (knot k) ≤ curve C (knot k)) (p j n : Nat) :
    A n (scaleAt p j) ≤ price C p j := by
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-policy p%e)*knot (policy p/e) x +
      policy p%e*knot (policy p/e+1) x := funext (interpolated e (policy p) he)
  rw [price,eq,pos.plus,pos.times,pos.times,curve_linear]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le ..)) (Nat.mul_le_mul_left _ (le ..))

abbrev tailRate := 680507877009974745206245

theorem normal (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : Deep.validBook D t m (segment 23 n) [])
    (h : Deep.Shape U) (fit : Fits C U) (M f : Nat)
    (low : den policy (route++strip 1048576 M)*f ≤
      thin policy (fun p j n => A n (scaleAt p j)) (route++strip 1048576 M) 0 1) :
    weight * (weight*f + Deep.receipts Q C D t (segment 23 n)) ≤
      weight * value (scan route Deep.seed).bins U + tailRate * moment3 C * (scan route Deep.seed).st.cube := by
  let F : Score := fun p j n => A n (scaleAt p j)
  have major := Deep.knots b ub cap
  have eq : thin policy (fun p j _ => price C p j) route 0 1 =
      thin policy F route 0 1 + thin policy (slack A C) route 0 1 := by
    rw [←thin_plus]
    congr 1
    funext p j n
    exact (Nat.add_sub_of_le (cap_from_knots b C major p j n)).symm
  obtain ⟨upper,cube⟩ := measured h fit
  rw [eq] at upper
  have vr : valid policy route := legal _ _
  apply Deep.algebra upper (discount b ub cap le ok) cube (den_pos vr)
  apply Nat.le_of_mul_le_mul_right _ (den_pos (legal 1048576 M))
  have z := priced C F (cap_from_knots b C major) M
  rw [den_append] at low
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left weight low) z)

end NDCSGeneral.Q3.Next
