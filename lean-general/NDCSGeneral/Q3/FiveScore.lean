import NDCSGeneral.Q3.Thinning

namespace NDCSGeneral.Q3.Three
open Sieve DP

def rowScore (a : Nat) (τ w : Nat → Nat) (p j d : Nat) :=
  1*scaled τ (bundle w) p j d + (a-1)*scaled τ w p j d

def jointScore (a b u v : Nat) (τ x : Nat → Nat) (p j d : Nat) :=
  u*b*rowScore a τ (firstRow x) p j d + v*a*rowScore b τ (secondRow x) p j d

theorem single_thin {M a n : Nat} {w τ : Nat → Nat} (h : rowDemand a w M)
    (le : M ≤ 7+n) (hv : valid τ (strip 7 n)) :
    a*den τ (strip 7 n) ≤ thin τ (rowScore a τ w) (strip 7 n) 0 1 := by
  have z := h n le τ hv
  rw [show envelope τ w (strip 7 n) [7] = _ from bundle_price w τ _ []] at z
  unfold rowScore
  rw [thin_linear,Nat.one_mul]
  exact Nat.le_trans z (Nat.add_le_add (thin_initial ..) (Nat.mul_le_mul_left _ (thin_initial ..)))

theorem joint_thin {M a b n : Nat} {x τ : Nat → Nat} (h : RowPair M a b x)
    (le : M ≤ 7+n) (hv : valid τ (strip 7 n)) (u v : Nat) :
    (u+v)*a*b*den τ (strip 7 n) ≤ thin τ (jointScore a b u v τ x) (strip 7 n) 0 1 := by
  unfold jointScore
  rw [thin_linear]
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ (single_thin h.2.1 le hv))
    (Nat.mul_le_mul_left _ (single_thin h.2.2 le hv)))
  exact Nat.le_of_eq (by grind)

/-- Numerical sufficiency statement. Neither the cover nor any shape
assumption occurs in these two price tests. -/
def FiveTest (a b u v : Nat) :=
  ∀ M (x : Nat → Nat), (∀ d, x d ≤ 3) →
    ∃ n τ, M ≤ 7+n ∧ valid τ (strip 7 n) ∧
      thin τ (jointScore a b u v τ x) (strip 7 n) 0 1 < (u+v)*a*b*den τ (strip 7 n)

theorem test_excludes {a b u v : Nat} (h : FiveTest a b u v) :
    ∀ M x, ¬RowPair M a b x := by
  intro M x row
  obtain ⟨n,τ,le,hv,lt⟩ := h M x row.1
  exact Nat.not_le_of_gt lt (joint_thin row le hv u v)

theorem of_five_tests (small : FiveTest 3 6 38 62) (balanced : FiveTest 4 5 46 54) :
    TripleRepeat :=
  of_two_prices (test_excludes small) (test_excludes balanced)

end NDCSGeneral.Q3.Three
