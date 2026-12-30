import NDCSGeneral.Q3.Capacity
import NDCSGeneral.Q3.Tail

namespace NDCSGeneral.Q3.Tail

/-- The hinge is in doubled units. The polynomial slack in the active
region is (4x - 3t)^2(2x + 3t). -/
theorem cube_hinge (x t : Nat) : 27*t^2*(2*x-t) ≤ 32*x^3 := by
  by_cases h : 2*x ≤ t
  · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]; exact Nat.zero_le _
  have d : 2*x-t+t = 2*x := by omega
  have eq : 27*t^2*(2*x-t) + 27*t^2*t = 27*t^2*(2*x) := by
    rw [← Nat.mul_add,d]
  have pos : 27*t^2*(2*x) ≤ 32*x^3 + 27*t^2*t := by
    rcases Nat.le_total (4*x) (3*t) with h|h
    · have e : 3*t = 4*x+(3*t-4*x) := by omega
      have z : 32*x^3 + 27*t^2*t = 27*t^2*(2*x) + (3*t-4*x)^2*(2*x+3*t) := by
        grind
      rw [z]; exact Nat.le_add_right ..
    have e : 4*x = 3*t+(4*x-3*t) := by omega
    have z : 32*x^3 + 27*t^2*t = 27*t^2*(2*x) + (4*x-3*t)^2*(2*x+3*t) := by
      grind
    rw [z]; exact Nat.le_add_right ..
  omega

theorem half_block (x p m : Nat) (le : m ≤ p) :
    27*m^3*(2*x-p) ≤ 32*x^3*(2*p-p) := by
  have h := Nat.mul_le_mul_right p (cube_hinge x p)
  have e : 2*p-p = p := by omega
  rw [e]
  calc
    _ ≤ 27*p^3*(2*x-p) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))
    _ = 27*p^2*(2*x-p)*p := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ _ := h

/-- Use floor(p/2) in doubled units above 2^22. For m < p this keeps
2t ≥ m and 2D ≥ 3m, exactly the two block inequalities needed. -/
theorem quarter_block (x p m : Nat) (lt : m < p) :
    81*m^3*(2*x-p/2) ≤ 256*x^3*(2*p-p/2) ∧ 3*m ≤ 2*(2*p-p/2) := by
  have h1 : m ≤ 2*(p/2) := by omega
  have h2 : 3*m ≤ 2*(2*p-p/2) := by omega
  refine ⟨?_,h2⟩
  calc
    _ = (3*m)*(27*m^2)*(2*x-p/2) := by rw [Nat.pow_succ]; grind
    _ ≤ (2*(2*p-p/2))*(27*(2*(p/2))^2)*(2*x-p/2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h2
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))
    _ = (8*(2*p-p/2))*(27*(p/2)^2*(2*x-p/2)) := by rw [Nat.mul_pow]; grind
    _ ≤ (8*(2*p-p/2))*(32*x^3) := Nat.mul_le_mul_left _ (cube_hinge x (p/2))
    _ = _ := by grind

theorem cubic_step (d x : Nat) (hd : 2 ≤ d) :
    2*(2*x)^3 + (d-2)*x^3 = (d+14)*x^3 := by
  rw [Nat.mul_pow]
  have e : d-2+16 = d+14 := by omega
  rw [←e,Nat.add_mul]
  grind


def growth (τ : Nat → Nat) : List Nat → Nat
  | [] => 1
  | p::qs => (2*p-τ p+14)*growth τ qs

theorem den_growth (τ : Nat → Nat) (qs : List Nat) : Sieve.den τ qs ≤ growth τ qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons p qs ih => exact Nat.mul_le_mul (Nat.le_add_right _ _) ih

/-- Uniform per-pivot cubic coefficient A/W within a block.
Charge every term using even the growth through the end of the block. -/
theorem block_price {τ w : Nat → Nat} {qs : List Nat} (S : List Nat)
    {W A m : Nat} (hm : ∀ n, w n ≤ m) (hv : Sieve.valid τ qs)
    (hc : ∀ p ∈ qs, ∀ x, W*(2*x-τ p) ≤ A*x^3*(2*p-τ p)) :
    W*envelope τ w qs S ≤ (m*2^S.length)^3 * (qs.length*A) * growth τ qs := by
  induction qs generalizing S with
  | nil => simp [envelope]
  | cons p qs ih =>
    let d := 2*p-τ p
    let x := m*2^S.length
    let G := growth τ qs
    let H := qs.length*A
    have hd : 2 ≤ d := by have := hv p (by simp); unfold d; omega
    have head : W*((2*capacity w S p-τ p)*Sieve.den τ qs) ≤ x^3*A*((d+14)*G) := by
      rw [← Nat.mul_assoc]
      have lm : W*(2*capacity w S p-τ p) ≤ A*x^3*d :=
        Nat.le_trans (Nat.mul_le_mul_left W (Nat.sub_le_sub_right
          (Nat.mul_le_mul_left 2 (capacity_limit hm S p)) _)) (hc p (by simp) x)
      apply Nat.le_trans (Nat.mul_le_mul lm (den_growth τ qs))
      rw [Nat.mul_comm A, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have step := fun R => ih R (hv := fun q h => hv q (List.mem_cons_of_mem p h))
      (hc := fun q h => hc q (List.mem_cons_of_mem p h))
    have yes := step (p::S)
    rw [List.length_cons,Nat.pow_succ 2 S.length,← Nat.mul_assoc m,Nat.mul_comm _ 2] at yes
    have rest : W*(2*envelope τ w qs (p::S)) + W*((d-2)*envelope τ w qs S) ≤
        x^3*H*((d+14)*G) := by
      rw [Nat.mul_left_comm W 2,Nat.mul_left_comm W (d-2)]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 yes)
        (Nat.mul_le_mul_left (d-2) (step S)))
      change 2*((2*x)^3*H*G) + (d-2)*(x^3*H*G) ≤ _
      rw [← Nat.mul_assoc,← Nat.mul_assoc 2,← Nat.mul_assoc (d-2),
        ← Nat.mul_assoc (d-2),← Nat.add_mul,← Nat.add_mul,cubic_step d x hd]
      exact Nat.le_of_eq (by ac_rfl)
    rw [envelope,Nat.mul_add,Nat.mul_add,Nat.add_assoc,List.length_cons,Nat.succ_mul qs.length A,growth]
    apply Nat.le_trans (Nat.add_le_add head rest)
    change x^3*A*((d+14)*G) + x^3*H*((d+14)*G) ≤ x^3*(H+A)*((d+14)*G)
    rw [Nat.add_comm H,Nat.mul_add (x^3) A H,Nat.add_mul (x^3*A) (x^3*H)]
    exact Nat.le_refl _

theorem growth_ratio {τ : Nat → Nat} {qs : List Nat} (b r : Nat)
    (h : ∀ p ∈ qs, 14*b ≤ r*(2*p-τ p)) :
    b^qs.length * growth τ qs ≤ (b+r)^qs.length * Sieve.den τ qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    specialize ih (fun q e => h q (List.mem_cons_of_mem _ e))
    have a : b*(2*p-τ p+14) ≤ (b+r)*(2*p-τ p) := by
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm b 14]
      exact Nat.add_le_add_left (h p (by simp)) _
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,growth,Sieve.den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ =
      (b^qs.length * growth τ qs)*(b*(2*p-τ p+14))))
      (Nat.le_trans (Nat.mul_le_mul ih a) (Nat.le_of_eq (by ac_rfl)))

theorem quarter_growth (qs : List Nat) (m : Nat) (hm : 0 < m)
    (lo : ∀ p ∈ qs, m < p) (cnt : 11*qs.length ≤ m) :
    2*growth (fun p => p/2) qs ≤ 5*Sieve.den (fun p => p/2) qs := by
  have h := growth_ratio (τ := fun p => p/2) (qs := qs) (3*m) 28
    (fun p e => by dsimp only; have := (quarter_block 0 p m (lo p e)).2; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < 3*m) (n := qs.length))
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 5]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 h)
  rw [← Nat.mul_assoc,← Nat.mul_assoc 5]
  exact Nat.mul_le_mul_right _ (block_growth m qs.length hm cnt)


theorem quarter_price {w : Nat → Nat} (qs S : List Nat) (m c : Nat)
    (hm : 0 < m) (lo : ∀ p ∈ qs, m < p) (cnt : 11*qs.length ≤ m)
    (cap : ∀ n, w n ≤ c) :
    2*(81*m^3)*envelope (fun p => p/2) w qs S ≤
      (c*2^S.length)^3*(qs.length*256)*(5*Sieve.den (fun p => p/2) qs) := by
  have valid : Sieve.valid (fun p => p/2) qs := by
    intro p e
    have := lo p e
    dsimp
    omega
  have h := block_price (A := 256) (W := 81*m^3) S cap valid
    (fun p e x => (quarter_block x p m (lo p e)).1)
  rw [Nat.mul_assoc 2]
  apply Nat.le_trans (Nat.mul_le_mul_left 2 h)
  rw [Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (quarter_growth qs m hm lo cnt)

end NDCSGeneral.Q3.Tail
