import NDCSGeneral.Q3.OneResult
import NDCSGeneral.Q3.TwoCost

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {D P S : List Nat} {p q t a b : Nat}

def bonus (t k j : Nat) := addition t (2^j) (2^(j-k))

theorem restore_trial {f : Nat → Nat} (rise : ∀ j, f j ≤ f (j+1))
    (m : p ∈ P) (h : 2 ≤ 2*p-schedule p) :
    (2*p-schedule p)*mass schedule (P.erase p) (fun S => f S.length) ≤
      mass schedule P (fun S => f S.length) := by
  rw [mass_perm (List.perm_cons_erase m) (by intro A B e; rw [e.length_eq]),extend]
  have z : mass schedule (P.erase p) (fun S => f S.length) ≤
      mass schedule (P.erase p) (fun S => f (p::S).length) := mono (fun _ _ => rise _)
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left 2 z) (Nat.le_refl _))
  rw [←Nat.add_mul,show 2+(2*p-schedule p-2)=2*p-schedule p by omega]
  exact Nat.le_refl _

theorem restore_all {f : Nat → Nat} (rise : ∀ j, f j ≤ f (j+1))
    (md : D.Nodup) (sub : D ⊆ P) (v : valid schedule D) :
    den schedule D * mass schedule (eraseAll P D) (fun S => f S.length) ≤
      mass schedule P (fun S => f S.length) := by
  induction D generalizing P with
  | nil => simp [den,eraseAll]
  | cons p D ih =>
    obtain ⟨np,md⟩ := List.nodup_cons.mp md
    obtain ⟨mp,sub⟩ := List.cons_subset.mp sub
    have sub' : D ⊆ P.erase p := fun x h =>
      (List.mem_erase_of_ne (show x ≠ p from fun eq => np (eq ▸ h))).mpr (sub h)
    rw [den,eraseAll,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih md sub' (valid_cons v)))
      (restore_trial rise mp (by have := v p (by simp); omega))

theorem bonus_rise (t k j : Nat) :
    bonus t k j ≤ bonus t k (j+1) := by
  have := Nat.pow_le_pow_right (by decide : 0<2) (show j-k ≤ j+1-k by omega)
  unfold bonus addition
  rw [Nat.pow_succ 2 j]; omega

theorem restored (nd : P.Nodup) (md : D.Nodup) (v : valid schedule D)
    (t k : Nat) (le : k*2^D.length ≤ den schedule D) :
    k*mass schedule P (gate D (bonus t D.length)) ≤
      mass schedule P (fun S => addition t (2^D.length*2^S.length) (2^S.length)) := by
  by_cases h : D ⊆ P
  · rw [gate_product nd md h,←Nat.mul_assoc]
    have z := restore_all (f := fun j => bonus t D.length (j+D.length))
      (fun j => by dsimp only; rw [show j+1+D.length=j+D.length+1 by omega]; exact bonus_rise ..) md h v
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    apply Nat.le_trans z
    apply mono
    intro S _
    simp only [bonus,Nat.add_sub_cancel,Nat.pow_add,Nat.mul_comm (2^S.length),Nat.le_refl]
  have z : mass schedule P (gate D (bonus t D.length)) = 0 := by
    rw [←zero_mass (τ := schedule) (P := P)]
    apply agree
    intro S hs
    exact if_neg (fun h' : D ⊆ S => h (List.Subset.trans h' hs.subset))
  rw [z,Nat.mul_zero]; exact Nat.zero_le _

theorem second_floor (hp : Leaf p) (l : 7 < p) : 16 ≤ 2*p-schedule p := by
  by_cases h : 3000 ≤ p
  · exact Nat.le_trans (by decide) (high_d h)
  have ok : (segment 7 2993).all (fun n => decide (16 ≤ 2*n-schedule n)) = true := by decide +kernel
  rw [←strip_segment (by decide : 7+2993 ≤ 262144),List.all_eq_true] at ok
  exact of_decide_eq_true (ok p (strip_mem.mpr ⟨l,by omega,hp.1,hp.ordinary.1,hp.2⟩))

def Usable (p : Nat) := Leaf p ∧ 7 ≤ p

theorem floor12 (h : Usable p) : 12 ≤ 2*p-schedule p := seven_min h.1 h.2

theorem valid_marks (h : ∀ q ∈ D, Usable q) : valid schedule D := by
  intro q m; have := floor12 (h q m); omega

theorem two_floor (ha : Usable a) (hb : Usable b) (ab : a ≠ b) :
    48*2^[a,b].length ≤ den schedule [a,b] := by
  simp only [den,Nat.mul_one,List.length_cons,List.length_nil]
  by_cases e : a=7
  · have := second_floor hb.1 (by have := hb.2; omega)
    exact Nat.le_trans (by decide) (Nat.mul_le_mul (floor12 ha) this)
  have := second_floor ha.1 (by have := ha.2; omega)
  exact Nat.le_trans (by decide) (Nat.mul_le_mul this (floor12 hb))

theorem base_cap2 (p j : Nat) : fixedFee p j ≤ 2*540*2^j := by
  unfold fixedFee baseCost addition; omega

theorem inc_cap2 (p j : Nat) : flexFee p j ≤ 2*24*2^j := by
  unfold flexFee addition; split <;> omega

end NDCSGeneral.Q3.Cells
