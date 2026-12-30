import Std

/-! Integer inequalities for the continuation of pass2/SIEVE.md.
All fractions are cleared. No assumption on the last block is made. -/
namespace NDCSGeneral.Q3.Tail

/-- The upper growth estimate on a subdivision, e.g. x=14. -/
theorem piece (b x n : Nat) (h : n*x ≤ b) :
    (b-n*x)*(b+x)^n ≤ b*b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul] at h ⊢
    have e : (b-(n*x+x))*(b+x) ≤ (b-n*x)*b := by
      rw [Nat.mul_add,show b-n*x = (b-(n*x+x))+x by omega, Nat.add_mul, Nat.mul_comm x b]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right x (by omega)) _
    rw [Nat.pow_succ,Nat.mul_comm ((b+x)^n),← Nat.mul_assoc,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ e)
      (by have := Nat.mul_le_mul_right b (ih (by omega)); grind)

/-- Bernoulli's inequality in the opposite direction, for subdividing
the factor before raising it to the number of primes. -/
theorem lower (b x n : Nat) :
    (b+n*x)*b^n ≤ b*(b+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (b+x) ih
    have he := Nat.mul_le_mul_right (b^n) (show (b+n*x+x)*b ≤ (b+n*x)*(b+x) by
      have := Nat.zero_le (n*x*x)
      grind)
    rw [Nat.succ_mul,Nat.pow_succ,Nat.pow_succ]
    grind

private theorem subfactor (b n : Nat) (hb : 0 < b) (hn : 33*n ≤ b) :
    521*(64*b+28)^n ≤ 528*(64*b)^n := by
  have h := piece (64*b) 28 n (by omega)
  have h1 := Nat.mul_le_mul_right ((64*b+28)^n)
    (show (64*b)*521 ≤ 528*(64*b-n*28) by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*b by omega)
  exact Nat.le_trans (by rw [← Nat.mul_assoc]; exact h1)
    (by have := Nat.mul_le_mul_left 528 h; grind)

private theorem split64 (b : Nat) :
    (b+28)*(64*b)^64 ≤ b*(64*b+28)^64 := by
  have h := lower (64*b) 28 64
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  rw [← Nat.mul_assoc,← Nat.mul_assoc 64 b, Nat.mul_add]
  exact h

/-- For a dyadic block starting at m, the hypothesis is implied by
the prime-count bound N ≤ 2m/l for l ≥ 22. -/
theorem block_growth (m n : Nat) (hm : 0 < m) (hn : 11*n ≤ m) :
    2*(3*m+28)^n ≤ 5*(3*m)^n := by
  let b := 3*m
  let A := (64*b)^n
  let B := (64*b+28)^n
  have h1 : (b+28)^n*A^64 ≤ b^n*B^64 := by
    have h := Nat.pow_le_pow_left (split64 b) n
    rw [Nat.mul_pow _ _ n,Nat.mul_pow b _ n,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 64 n,
      Nat.pow_mul,Nat.pow_mul] at h
    exact h
  have h2 : 521^64*B^64 ≤ 528^64*A^64 := by
    have h := Nat.pow_le_pow_left (subfactor b n (by unfold b; omega) (by unfold b; omega)) 64
    rw [Nat.mul_pow,Nat.mul_pow] at h
    exact h
  have h3 : 2*528^64 ≤ 5*521^64 := by decide +kernel
  have hb : 0 < 64*b := by unfold b; omega
  have hpos : 0 < 521^64 * A^64 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos hb))
  change 2*(b+28)^n ≤ 5*b^n
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ = (2*521^64)*((b+28)^n*A^64) := by ac_rfl
    _ ≤ (2*521^64)*(b^n*B^64) := Nat.mul_le_mul_left _ h1
    _ = (2*b^n)*(521^64*B^64) := by ac_rfl
    _ ≤ (2*b^n)*(528^64*A^64) := Nat.mul_le_mul_left _ h2
    _ = (b^n*A^64)*(2*528^64) := by ac_rfl
    _ ≤ (b^n*A^64)*(5*521^64) := Nat.mul_le_mul_left _ h3
    _ = _ := by ac_rfl

/-- Any finite sequence of charges on a common denominator. -/
theorem geometric (w : Nat → Nat) (h : ∀ i, 8*w (i+1) ≤ 5*w i) (n : Nat) :
    3*((List.range n).map w).sum + 8*w n ≤ 8*w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    have := h n
    omega

end NDCSGeneral.Q3.Tail
