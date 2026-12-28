import NDCSGeneral.Q3.ExtraDP

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

def Prime (p : Nat) := Leaf p ∧ 7 < p
def Forces (w : Nat → Nat) (D : Trials) :=
  ∀ n, w n ≠ 0 → ∀ a ∈ D, a ∣ n

def Supported (u : Kind) (D : Trials) (w : Nat → Nat) :=
  D.Nodup ∧ (∀ i ∈ D, Prime i) ∧ D.length = u.k ∧ Forces w D ∧ ∀ n, w n ≤ u.add

def increase (u : Kind) (w : Nat → Nat) (p : Nat) (S : Trials) :=
  delta (plan p) (u.base*2^S.length) (capacity w S p)

def masked (u : Kind) (t i j : Nat) := delta t (u.base*2^j) (u.add*2^(j-i))

variable {u : Kind} {D P S : Trials} {w : Nat → Nat} {p a b i t : Nat}

theorem delta_mono {n m x y : Nat} (h : n ≤ m) (e : x ≤ y) :
    delta t n x ≤ delta t m y := by unfold delta; omega

theorem forced (md : D.Nodup) (pr : ∀ q ∈ D, Leaf q) (req : Forces w D)
    (cap : ∀ n, w n ≤ a) (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (n : Nat) :
    2^D.length * capacity w S n ≤ a * (odds n S D * 2^S.length) := by
  induction S generalizing n with
  | nil =>
    by_cases e : w n = 0
    · simp [capacity,e]
    rw [odds_all (req n e),capacity,List.length_nil,Nat.pow_zero,Nat.mul_one,Nat.mul_comm a]
    exact Nat.mul_le_mul_left _ (cap _)
  | cons q S ih =>
    obtain ⟨nq,ns⟩ := List.nodup_cons.mp ns
    specialize ih ns (fun x m => ps x (List.mem_cons_of_mem _ m))
    rw [capacity,List.length_cons,Nat.pow_succ,Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add (ih n) (ih (n*q)))
    rw [←Nat.mul_add,←Nat.add_mul,odds_step md pr (ps q (by simp)) nq]
    exact Nat.le_of_eq (by ac_rfl)

theorem via_gate (md : D.Nodup) (pr : ∀ q ∈ D, Leaf q) (req : Forces w D)
    (cap : ∀ n, w n ≤ u.add) (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q)
    (hp : Leaf p) (np : p ∉ D) :
    increase u w p S ≤ gate D (masked u (plan p) D.length) S := by
  have h := forced md pr req cap ns ps p
  rw [odds_gate hp np pr] at h
  have pos : 0 < (2:Nat)^D.length := Nat.pow_pos (by decide)
  unfold gate
  split
  · next sub =>
      rw [if_pos sub,Nat.one_mul] at h
      apply delta_mono (Nat.le_refl _)
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [Nat.mul_left_comm,←Nat.pow_add,Nat.add_sub_of_le (slot_length md sub)]
      exact h
  next no =>
    rw [if_neg no,Nat.zero_mul,Nat.mul_zero] at h
    have z : capacity w S p ≤ 0 := by
      apply Nat.le_of_mul_le_mul_left _ pos; rw [Nat.mul_zero]; exact h
    simp [increase,delta,Nat.eq_zero_of_le_zero z]

theorem zero_gate (no : ¬D ⊆ P) (f : Nat → Nat) :
    mass plan P (gate D f) = 0 := by
  rw [←zero_mass (τ := plan) (P := P)]
  apply agree
  intro S hs
  exact if_neg (fun h : D ⊆ S => no (List.Subset.trans h hs.subset))

theorem masked_rise (u : Kind) (t i j : Nat) : masked u t i j ≤ masked u t i (j+1) :=
  delta_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem restore_trial {f : Nat → Nat} (rise : ∀ j, f j ≤ f (j+1))
    (m : p ∈ P) (h : 2 ≤ 2*p-plan p) :
    (2*p-plan p)*mass plan (P.erase p) (fun S => f S.length) ≤
      mass plan P (fun S => f S.length) := by
  rw [mass_perm (List.perm_cons_erase m) (by intro A B e; rw [e.length_eq]),DP.extend]
  have z : mass plan (P.erase p) (fun S => f S.length) ≤
      mass plan (P.erase p) (fun S => f (p::S).length) := mono (fun _ _ => rise _)
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left 2 z) (Nat.le_refl _))
  rw [←Nat.add_mul,show 2+(2*p-plan p-2)=2*p-plan p by omega]
  exact Nat.le_refl _

theorem restore_all {f : Nat → Nat} (rise : ∀ j, f j ≤ f (j+1))
    (md : D.Nodup) (sub : D ⊆ P) (v : valid plan D) :
    den plan D * mass plan (eraseAll P D) (fun S => f S.length) ≤
      mass plan P (fun S => f S.length) := by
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

def floorD (i : Nat) := if i=1 then 8 else if i=2 then 80 else 960

theorem restore (nd : P.Nodup) (md : D.Nodup) (v : valid plan D)
    (sub : D ⊆ P) (le : floorD D.length*2^D.length ≤ den plan D)
    (l : least D.length ≤ p) (u : Kind) :
    floorD D.length*mass plan P (gate D (masked u (plan p) D.length)) ≤
      mass plan P (fun S => bumpFee u D.length p S.length) := by
  rw [gate_product nd md sub,←Nat.mul_assoc]
  have z := restore_all (f := fun j => masked u (plan p) D.length (j+D.length))
    (fun j => by dsimp only; rw [show j+1+D.length=j+D.length+1 by omega]; exact masked_rise ..)
    md sub v
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  apply Nat.le_trans z
  apply mono
  intro S _
  dsimp only
  rw [bumpFee,if_neg (Nat.not_lt_of_ge l),masked,Nat.add_sub_cancel,Nat.pow_add,
    Nat.mul_comm (2^S.length),Nat.mul_assoc]
  exact Nat.le_refl _

end NDCSGeneral.Q3.Grid
