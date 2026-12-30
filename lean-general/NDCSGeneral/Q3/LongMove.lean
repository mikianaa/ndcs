import NDCSGeneral.Q3.LongShape

namespace NDCSGeneral.Q3.Wide
open DP Sieve Cells
variable {P B D E S : List Nat} {a b p : Nat}

theorem permuted (D : List Nat) (high hit : Bool) (p : Nat) (S E : List Nat) (h : S.Perm E) :
    charge high hit D p S = charge high hit D p E := by rw [charge,charge,h.length_eq,free_perm D h]

theorem move_price (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P) (x : a ∉ D) (y : b ∈ D)
    (le : 2*a-plan a ≤ 2*b-plan b) (high hit : Bool) (p : Nat) :
    mass plan P (charge high hit D p) ≤ mass plan P (charge high hit (replaceAll D a b) p) := by
  have ne : a ≠ b := by rintro rfl; contradiction
  apply swap_groups nd ha hb ne le (permuted D high hit p) (permuted _ high hit p)
  intro S na nb
  have e := free_replace y na nb
  have ma : a ∈ replaceAll D a b := (replaced y _).mpr (.inl rfl)
  have mb : b ∉ replaceAll D a b := by rw [replaced y]; simp [Ne.symm ne]
  simp only [charge,free_cons,List.length_cons,if_pos y,if_neg x,if_pos ma,if_neg mb,e,
    true_and]
  exact anti (Nat.le_succ _) _ _ _ _

def Best (B P : List Nat) :=
  ∀ a ∈ B, ∀ b ∈ P, b ∉ B → 2*a-plan a ≤ 2*b-plan b

theorem place_inside (nd : P.Nodup) (nb : B.Nodup) (sub : B ⊆ P) (ord : Best B P)
    (h : D ⊆ P) (le : D.length ≤ B.length) (high hit : Bool) (p : Nat) :
    mass plan P (charge high hit D p) ≤ mass plan P (charge high hit B p) := by
  generalize eq : freeN D B = n
  induction n using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases c : D ⊆ B
    · exact mono fun S _ => anti (free_anti c S) _ _ _ _
    obtain ⟨b,m,bx⟩ : ∃ b ∈ D, b ∉ B := by
      apply Classical.byContradiction
      intro no; exact c (fun r u => Classical.byContradiction (fun v => no ⟨r,u,v⟩))
    obtain ⟨a,u,ax⟩ : ∃ a ∈ B, a ∉ D := by
      apply Classical.byContradiction
      intro no
      have t : b::B ⊆ D := List.cons_subset.mpr ⟨m,fun r e =>
        Classical.byContradiction (fun v => no ⟨r,e,v⟩)⟩
      have := slot_length (List.nodup_cons.mpr ⟨bx,nb⟩) t
      simp at this; omega
    apply Nat.le_trans (move_price nd (sub u) (h m) ax m (ord a u b (h m) bx) high hit p)
    have dec : freeN (replaceAll D a b) B < n := by
      have g := List.perm_cons_erase u
      have v : b ∉ B.erase a := fun e => bx (List.mem_of_mem_erase e)
      have ma : a ∈ replaceAll D a b := (replaced m _).mpr (.inl rfl)
      rw [←eq,free_perm D g,free_perm (replaceAll D a b) g,free_cons,free_cons,if_neg ax,if_pos ma,
        free_replace m nb.not_mem_erase v]
      omega
    apply ih _ dec _ _ rfl
    · intro i mi
      rcases (replaced m _).mp mi with rfl|z
      · exact sub u
      exact h z.1
    simpa [replaceAll] using le

theorem place (nd : P.Nodup) (nb : B.Nodup) (sub : B ⊆ P) (ord : Best B P)
    (le : D.length ≤ B.length) (high hit : Bool) (p : Nat) :
    mass plan P (charge high hit D p) ≤ mass plan P (charge high hit B p) := by
  let E := D.filter (fun i => decide (i ∈ P))
  have h : E ⊆ P := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  apply Nat.le_trans _ (place_inside nd nb sub ord h (Nat.le_trans (List.length_filter_le ..) le) high hit p)
  apply mono
  intro S hs
  have e : freeN D S = freeN E S := by
    apply free_eq; intro i m; simp [E,hs.subset m]
  rw [charge,charge,e]
  exact Nat.le_refl _

theorem tensor (P B : List Nat) (f : Test) : mass plan (P++B) f =
    mass plan P (fun S => mass plan B (fun T => f (S++T))) := by
  induction P generalizing f with
  | nil => rfl
  | cons p P ih =>
    rw [List.cons_append,mass,ih,mass]
    apply agree
    intro S _
    rw [←linear]
    rfl

theorem wide_free_join {S T : List Nat} (h : ∀ r ∈ S, r ∉ B) (sub : T ⊆ B) :
    freeN B (S++T) = S.length := by
  have a : S.filter (fun r => decide (r ∉ B)) = S := List.filter_eq_self.mpr
    (fun r m => decide_eq_true (h _ m))
  have b : T.filter (fun r => decide (r ∉ B)) = [] := List.filter_eq_nil_iff.mpr
    (by intro r m; simp [sub m])
  rw [freeN,List.filter_append,a,b,List.append_nil]


def first := [11,7]
def blended (high hit : Bool) (p j : Nat) :=
  mass plan first (fun S => amount high hit p (j+S.length) j)

theorem blend (nd : (P++first).Nodup) (high hit : Bool) (p : Nat) :
    mass plan (P++first) (charge high hit first p) =
      mass plan P (fun S => blended high hit p S.length) := by
  rw [tensor]
  apply agree
  intro S hs
  unfold blended
  apply agree
  intro T ht
  have dis : ∀ r ∈ S, r ∉ first := fun r m t => (List.nodup_append.mp nd).2.2 r (hs.subset m) r t rfl
  rw [charge,List.length_append,wide_free_join dis ht.subset]

end NDCSGeneral.Q3.Wide
