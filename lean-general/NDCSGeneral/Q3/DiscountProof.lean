import NDCSGeneral.Q3.RefundCheck

namespace NDCSGeneral.Q3.Three
open DP Sieve

theorem collect_bound {x : Nat → Nat} (cap : ∀ d, x d ≤ 3) (X Y H : Trials) :
    den four H * den four (X++Y) * collect X H ≤
      weight * history H (thin four (cost x) (X++Y)) := by
  induction X generalizing H with
  | nil => simp [collect]
  | cons p X ih =>
    rw [List.cons_append,thin_step,collect,Nat.mul_add,Nat.mul_add weight]
    apply Nat.add_le_add
    · have e := Nat.mul_le_mul_left (den four (X++Y)) (refunds_le cap H p)
      rw [den] at e
      rw [den]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    specialize ih (p::H)
    rw [den] at ih
    rw [den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ih

theorem discount36 : Discount36 := by
  intro x cap
  have e := collect_bound cap (strip 7 502) (strip 509 261635) []
  rw [←strip_add,strip_segment (b := 7) (n := 502) (by decide),refund_check,den,Nat.one_mul] at e
  exact Nat.le_trans (Nat.mul_le_mul_left _ (show saving36 ≤
    95145688135750958012906907644620026000 by decide +kernel)) e

end NDCSGeneral.Q3.Three
