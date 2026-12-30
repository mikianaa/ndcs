import NDCSGeneral.Q3.RankCounts

namespace NDCSGeneral.Q3.Cells
open DP Sieve

variable {P B D E S : List Nat} {a b p k : Nat}

theorem free_perm (D : List Nat) (h : S.Perm E) : freeN D S = freeN D E :=
  (h.filter _).length_eq

theorem price_perm (D : List Nat) (k p : Nat) (S E : List Nat) (h : S.Perm E) :
    priceD D k p S = priceD D k p E := by rw [priceD,priceD,h.length_eq,free_perm D h]

theorem free_eq (h : ∀ r ∈ S, r ∈ D ↔ r ∈ E) : freeN D S = freeN E S := by
  unfold freeN
  congr 1
  apply List.filter_congr
  intro i m
  simp [h i m]

theorem free_anti (h : D ⊆ E) (S : List Nat) : freeN E S ≤ freeN D S := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons p S ih =>
    rw [free_cons,free_cons]
    by_cases e : p ∈ D
    · rw [if_pos e,if_pos (h e)]; exact ih
    rw [if_neg e]; split <;> omega

theorem slot_length {L R : List Nat} (nd : L.Nodup) (s : L ⊆ R) : L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x L ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    have z := ih (R := R.erase x) nd (fun y v =>
      (List.mem_erase_of_ne (show y ≠ x from fun e => nx (e ▸ v))).mpr (u v))
    rw [(List.perm_cons_erase m).length_eq,List.length_cons,List.length_cons]; omega

def replaceAll (D : List Nat) (a b : Nat) := D.map (fun i => if i=b then a else i)

theorem replaced (h : b ∈ D) (i : Nat) :
    i ∈ replaceAll D a b ↔ i=a ∨ (i ∈ D ∧ i≠b) := by
  simp only [replaceAll,List.mem_map]
  constructor
  · rintro ⟨j,m,e⟩; split at e <;> grind
  rintro (rfl|⟨m,e⟩)
  · exact ⟨b,h,if_pos rfl⟩
  exact ⟨i,m,if_neg e⟩

theorem free_replace (m : b ∈ D) (x : a ∉ S) (y : b ∉ S) :
    freeN D S = freeN (replaceAll D a b) S := by
  apply free_eq
  intro i mi
  rw [replaced m]; grind

theorem move_price (nd : P.Nodup) (ha : a ∈ P) (hb : b ∈ P) (x : a ∉ D) (y : b ∈ D)
    (le : 2*a-schedule a ≤ 2*b-schedule b) (k p : Nat) :
    mass schedule P (priceD D k p) ≤ mass schedule P (priceD (replaceAll D a b) k p) := by
  have ne : a ≠ b := by rintro rfl; contradiction
  apply swap_groups nd ha hb ne le (price_perm D k p) (price_perm _ k p)
  intro S na nb
  have e := free_replace y na nb
  have ma : a ∈ replaceAll D a b := (replaced y _).mpr (.inl rfl)
  have mb : b ∉ replaceAll D a b := by rw [replaced y]; simp [Ne.symm ne]
  simp only [priceD,free_cons,List.length_cons,if_pos y,if_neg x,if_pos ma,if_neg mb,e,
    true_and]
  exact rank_mono (Nat.le_succ _)

def Best (B P : List Nat) :=
  ∀ a ∈ B, ∀ b ∈ P, b ∉ B → 2*a-schedule a ≤ 2*b-schedule b

theorem place_inside (nd : P.Nodup) (nb : B.Nodup) (sub : B ⊆ P) (ord : Best B P)
    (h : D ⊆ P) (le : D.length ≤ B.length) (k p : Nat) :
    mass schedule P (priceD D k p) ≤ mass schedule P (priceD B k p) := by
  generalize eq : freeN D B = n
  induction n using Nat.strongRecOn generalizing D with
  | ind n ih =>
    by_cases c : D ⊆ B
    · exact mono fun S _ => rank_mono (free_anti c S)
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
    apply Nat.le_trans (move_price nd (sub u) (h m) ax m (ord a u b (h m) bx) k p)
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
    (le : D.length ≤ B.length) (k p : Nat) :
    mass schedule P (priceD D k p) ≤ mass schedule P (priceD B k p) := by
  let E := D.filter (fun i => decide (i ∈ P))
  have h : E ⊆ P := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  apply Nat.le_trans _ (place_inside nd nb sub ord h (Nat.le_trans (List.length_filter_le ..) le) k p)
  apply mono
  intro S hs
  have e : freeN D S = freeN E S := by
    apply free_eq; intro i m; simp [E,hs.subset m]
  rw [priceD,priceD,e]
  exact Nat.le_refl _

end NDCSGeneral.Q3.Cells
