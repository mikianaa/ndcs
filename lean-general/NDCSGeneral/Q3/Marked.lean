import NDCSGeneral.Q3.Prefix

namespace NDCSGeneral.Q3.DP
open Sieve

variable {τ : Nat → Nat} {P Q L : List Nat} {p q k W j : Nat}

theorem mass_perm (h : P.Perm Q) {f : Test} (hf : ∀ X Y : List Nat, X.Perm Y → f X = f Y) :
    mass τ P f = mass τ Q f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    rw [mass,mass]
    apply ih
    intro X Y e
    rw [hf _ _ (e.cons a),hf _ _ e]
  | swap a b X =>
    simp only [mass]
    apply agree
    intro S _
    rw [hf _ _ (.swap a b S)]
    grind
  | trans _ _ ih jh => exact (ih hf).trans (jh hf)

theorem low_perm (h : P.Perm Q) : low τ P j = low τ Q j := by
  apply mass_perm h
  intro X Y e
  rw [e.length_eq]

theorem marked_perm (h : P.Perm Q) : marked τ P p j = marked τ Q p j := by
  apply mass_perm h
  intro X Y e
  simp only [e.length_eq,e.mem_iff]

/-- Remove a trial completely, then force one success with numerator two. -/
theorem excluded (nd : P.Nodup) (hp : p ∈ P) :
    marked τ P p j = 2*prev (low τ (P.erase p)) j := by
  rw [marked_perm (List.perm_cons_erase hp)]
  exact forced nd.not_mem_erase

/-- Compare at the same total count, including the probability of the mark.
No division by a possibly zero stratum mass. -/
theorem exchange (nd : P.Nodup) (hp : p ∈ P) (hq : q ∈ P)
    (d : 2*p-τ p ≤ 2*q-τ q) :
    marked τ P q j ≤ marked τ P p j := by
  by_cases e : p=q
  · subst p; exact Nat.le_refl _
  rw [excluded nd hq,excluded nd hp]
  cases j with
  | zero => exact Nat.le_refl _
  | succ j =>
    rw [prev,prev,low_perm (List.perm_cons_erase ((List.mem_erase_of_ne e).mpr hp)),
      low_perm (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm e)).mpr hq)),
      List.erase_comm q p,count_law,count_law]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right d 2)) _)

def restricted (p : Nat) (g : Nat → Nat) (S : List Nat) :=
  if p ∈ S then g S.length else 0

theorem marked_dot (g : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → W*marked τ P p j ≤ den τ P*read L j) :
    W*mass τ P (fun S => if S.length < n then restricted p g S else 0) ≤ den τ P*dot g L n := by
  induction n with
  | zero => simp [zero_mass,dot]
  | succ n ih =>
    have e : (fun S : List Nat => if S.length < n+1 then restricted p g S else 0) =
        fun S => (if S.length < n then restricted p g S else 0) +
          g n * (if S.length = n ∧ p ∈ S then 1 else 0) := by
      funext S
      by_cases a : p ∈ S
      · rcases Nat.lt_trichotomy S.length n with h|h|h
        · simp [h,Nat.ne_of_lt h,show S.length < n+1 by omega]
        · simp [restricted,h,a]
        simp [show ¬ S.length < n+1 by omega,show ¬ S.length < n by omega,Nat.ne_of_gt h]
      simp [restricted,a]
    rw [e,plus,scale,dot,Nat.mul_add,Nat.mul_add]
    refine Nat.add_le_add (ih fun j hj => h _ (by omega)) ?_
    rw [Nat.mul_left_comm W,Nat.mul_left_comm (den τ P)]
    exact Nat.mul_le_mul_left _ (h n (by omega))

/-- A common marked vector at the best available coordinate bounds any
one-coordinate nonnegative bonus. Omitted bonuses are paid separately. -/
theorem exchange_fee (nd : P.Nodup) (hp : p ∈ P) (hq : q ∈ P)
    (d : 2*p-τ p ≤ 2*q-τ q) (h : Below W (den τ P) k (marked τ P p) L)
    (g : Nat → Nat) {D : Nat} (pos : 0 < D) :
    W*mass τ P (fun S => if S.length < k+1 then restricted q g S else 0) ≤
      den τ P * D * up (dot g L (k+1)) D := by
  apply Nat.le_trans (marked_dot (L := L) g _ ?_)
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ceiling _ _ pos)
  intro j hj
  exact Nat.le_trans (Nat.mul_le_mul_left _ (exchange nd hp hq d)) (h.2 j (by omega))

theorem excluded_moment (nd : P.Nodup) (hp : p ∈ P) :
    mass τ P (restricted p (fun j => (2^j)^3)) = 16*moment τ (P.erase p) := by
  rw [mass_perm (List.perm_cons_erase hp) (by
    intro X Y e
    simp only [restricted,e.length_eq,e.mem_iff]),mass]
  unfold moment
  rw [←scale]
  apply agree
  intro S hs
  have h : p ∉ S := fun m => nd.not_mem_erase (hs.subset m)
  simp [restricted,h,Nat.pow_succ 2 S.length,Nat.mul_pow]
  omega

end NDCSGeneral.Q3.DP
