import NDCSGeneral.Q3.Continuation

namespace NDCSGeneral.Q3.DP
open Sieve

theorem series_join {i j n m : Nat} (e : i+n=j) (a : series i n = true)
    (b : series j m = true) : series i (n+m) = true := by
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [series,Bool.and_eq_true] at b
    rw [← Nat.add_assoc,series,ih b.1,←Nat.add_assoc,e,b.2]
    rfl

theorem series_limit {i : Nat} (hi : i ≤ 480) (a : series 0 i = true)
    {X : List Nat} (tail : Limit sched X weight (rate i)) :
    Limit sched (strip 262144 (i*8192) ++ X) weight (rate 0) := by
  induction i generalizing X with
  | zero => simpa [strip] using tail
  | succ i ih =>
    rw [series,Bool.and_eq_true,Nat.zero_add] at a
    rw [Nat.succ_mul,strip_add,List.append_assoc]
    exact ih (by omega) a.1 (band_step (by omega) a.2 tail)

theorem terminal_rate :
    weight*5120 ≤ rate 480*(2673*(2^22)^2) := by decide +kernel

theorem final_segment (r : Nat) :
    Limit sched (strip 4194304 (2^(22+r)-4194304)) weight (rate 480) :=
  rescale (dyadic_limit r 22 (by decide)) (by decide +kernel) terminal_rate

theorem pad_lower (τ w : Nat → Nat) (X Y S : List Nat) :
    envelope τ w X S * den τ Y ≤ envelope τ w (X++Y) S := by
  induction X generalizing S with
  | nil => simp [envelope]
  | cons p X ih =>
    rw [List.cons_append,envelope,envelope,den_append,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc,Nat.mul_assoc 2,Nat.mul_assoc (2*p-τ p-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (ih _)))
      (Nat.mul_le_mul_left _ (ih _))

theorem shorten {X Y : List Nat} {W B : Nat} {τ : Nat → Nat}
    (tail : Limit τ (X++Y) W B) (v : valid τ Y) : Limit τ X W B := by
  intro w c cap S
  apply Nat.le_of_mul_le_mul_right _ (den_pos v)
  rw [Nat.mul_assoc,Nat.mul_assoc _ (den τ X),←den_append]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (pad_lower _ _ _ _ _)) (tail _ _ cap _)

theorem continuation (a : series 0 480 = true) (n : Nat) :
    Limit sched (strip 262144 n) weight (rate 0) := by
  have e (r : Nat) : 262144 + r ≤ 2^(22+r) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [← Nat.add_assoc 22,Nat.pow_succ]
      omega
  have ub : 4194304 ≤ 2^(22+n) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 22 ≤ 22+n)
  have h := series_limit (Nat.le_refl _) a (final_segment n)
  change Limit sched (strip 262144 (480*8192) ++
    strip (262144+480*8192) (2^(22+n)-4194304)) weight (rate 0) at h
  rw [←strip_add] at h
  have le := e n
  let d := 2^(22+n)-4194304
  have eq : 480*8192+d = n+(480*8192+d-n) := by unfold d; omega
  rw [eq,strip_add] at h
  exact shorten h (strip_valid _ _)

end NDCSGeneral.Q3.DP
