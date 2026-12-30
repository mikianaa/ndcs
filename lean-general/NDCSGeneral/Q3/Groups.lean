import NDCSGeneral.Q3.Marked

namespace NDCSGeneral.Q3.DP
open Sieve

variable {τ : Nat → Nat} {P D : List Nat} {a b p j : Nat}

def gate (D : List Nat) (g : Nat → Nat) (S : List Nat) : Nat :=
  if D ⊆ S then g S.length else 0

def eraseAll (P : List Nat) : List Nat → List Nat
  | [] => P
  | a::D => eraseAll (P.erase a) D

theorem gate_perm {Q : List Nat} (e : P.Perm Q) (g : Nat → Nat) :
    mass τ P (gate D g) = mass τ Q (gate D g) := by
  apply mass_perm e
  intro X Y h
  have : D ⊆ X ↔ D ⊆ Y := ⟨fun k _ m => h.mem_iff.mp (k m), fun k _ m => h.mem_iff.mpr (k m)⟩
  simp only [gate,this,h.length_eq]

theorem gate_force (np : p ∉ P) (nm : p ∉ D) (g : Nat → Nat) :
    mass τ (p::P) (gate (p::D) g) = 2*mass τ P (gate D (fun j => g (j+1))) := by
  rw [mass,←scale]
  apply agree
  intro S hs
  have h : p ∉ S := fun k => np (hs.subset k)
  have e : D ⊆ p::S ↔ D ⊆ S := by
    refine ⟨fun u x m => ?_,List.subset_cons_of_subset p⟩
    exact (List.mem_cons.mp (u m)).resolve_left (fun eq => nm (eq ▸ m))
  simp [gate,List.cons_subset,e,h]

/-- The mass includes the probability of jointly succeeding on every required trial. -/
theorem gate_product (nd : P.Nodup) (md : D.Nodup) (sub : D ⊆ P) (g : Nat → Nat) :
    mass τ P (gate D g) =
    2^D.length * mass τ (eraseAll P D) (fun S => g (S.length + D.length)) := by
  induction D generalizing P g with
  | nil => simp [eraseAll]; apply agree; intros; simp [gate]
  | cons p D ih =>
    obtain ⟨np,md⟩ := List.nodup_cons.mp md
    obtain ⟨hp,sub⟩ := List.cons_subset.mp sub
    have sub' : D ⊆ P.erase p := fun x h =>
      (List.mem_erase_of_ne (show x ≠ p from fun eq => np (eq ▸ h))).mpr (sub h)
    rw [gate_perm (List.perm_cons_erase hp),gate_force nd.not_mem_erase np,
      ih (nd.erase p) md sub',eraseAll,List.length_cons,Nat.pow_succ,
      Nat.mul_comm _ 2, Nat.mul_assoc]
    simp only [Nat.add_assoc]

theorem gate_cube (nd : P.Nodup) (md : D.Nodup) (sub : D ⊆ P) :
    mass τ P (gate D (fun j => (2^j)^3)) = 16^D.length * moment τ (eraseAll P D) := by
  rw [gate_product nd md sub]
  simp only [Nat.pow_add,Nat.mul_pow]
  unfold moment
  rw [show 16 = 2*2^3 by decide,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm D.length 3,
    Nat.pow_mul,Nat.mul_assoc,←scale ((2^3)^D.length)]
  congr 1; apply agree; intros; exact Nat.mul_comm ..

/-- A two-coordinate exchange. The background may contain any number of
other marks in either group. Fixing the total count just zeros other strata. -/
theorem swap_groups {f g : Test} (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (d : 2*a-τ a ≤ 2*b-τ b)
    (pf : ∀ X Y : List Nat, X.Perm Y → f X = f Y)
    (pg : ∀ X Y : List Nat, X.Perm Y → g X = g Y)
    (pay : ∀ S : List Nat, a ∉ S → b ∉ S →
      f S = g S ∧ f (a::b::S) = g (a::b::S) ∧
      f (a::S) = g (b::S) ∧ f (b::S) = g (a::S) ∧ f (a::S) ≤ f (b::S)) :
    mass τ P f ≤ mass τ P g := by
  have e := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hb)).cons a)
  rw [mass_perm e pf,mass_perm e pg,mass,mass,mass,mass]
  apply mono
  intro S hs
  have na : a ∉ S := fun h => nd.not_mem_erase (List.mem_of_mem_erase (hs.subset h))
  have nb : b ∉ S := fun h => (nd.erase a).not_mem_erase (hs.subset h)
  obtain ⟨x,y,z,w,l⟩ := pay S na nb
  have k := Nat.sub_le_sub_right d 2
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le k
  rw [←x,←y,←z,←w,hm]
  have := Nat.mul_le_mul_left m l
  grind

theorem gate_swap (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P)
    (ma : a ∉ D) (mb : b ∉ D) (d : 2*a-τ a ≤ 2*b-τ b) (g : Nat → Nat) :
    mass τ P (gate (b::D) g) ≤ mass τ P (gate (a::D) g) := by
  by_cases e : a=b
  · subst a; exact Nat.le_refl _
  apply swap_groups nd ha hb e d
  · intro X Y h
    have : b::D ⊆ X ↔ b::D ⊆ Y :=
      ⟨fun k _ m => h.mem_iff.mp (k m), fun k _ m => h.mem_iff.mpr (k m)⟩
    simp only [gate,this,h.length_eq]
  · intro X Y h
    have : a::D ⊆ X ↔ a::D ⊆ Y :=
      ⟨fun k _ m => h.mem_iff.mp (k m), fun k _ m => h.mem_iff.mpr (k m)⟩
    simp only [gate,this,h.length_eq]
  intro S na nb
  have eq (p : Nat) (np : p ∉ D) : D ⊆ p::S ↔ D ⊆ S := by
    refine ⟨fun u x m => ?_,List.subset_cons_of_subset p⟩
    exact (List.mem_cons.mp (u m)).resolve_left (fun h => np (h ▸ m))
  simp [gate,List.cons_subset,na,nb,e,Ne.symm e,eq a ma,eq b mb]

end NDCSGeneral.Q3.DP
