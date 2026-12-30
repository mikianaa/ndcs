import NDCSGeneral.Q3.PruneDemand

namespace NDCSGeneral.Q3.Pure
open Grid Cells Twenty

def Literal (s : Family) (b : Int) (P : Board) :=
  ∀ i ∈ [P.a,P.b,P.c,P.d], ∀ j k, CellUse s b i.row i.col j 7 →
    CellUse s b i.row i.col k 7 → j ≠ k → s.a (j*7)%7 ≠ s.a (k*7)%7

variable {s : Family} {b c d : Int} {P : Board} {F G : Choice} {M : Nat}

theorem live_slots (s : Family) (b : Int) (col : Columns false (board (s.a 15) (s.a 30) c d d))
    (dist : Distinct (board (s.a 15) (s.a 30) c d d))
    (ok : actual s b (board (s.a 15) (s.a 30) c d d) ∈ lastSeven) :
    s.mem 35 ∧ s.mem 70 ∧ s.mem 105 ∧ s.mem 210 := by
  have all : ∀ x ∈ cols, ∀ y ∈ cols, ∀ z ∈ pts, ∀ t ∈ pts,
      Grid.cut x y z t ∈ lastSeven →
        x ≠ nilVec ∧ y ≠ nilVec ∧ z ≠ nilVec ∧ t ≠ nilVec := by decide +kernel
  obtain ⟨x,y,z,t⟩ := all _ (col_incidence s b (j := 5) (by decide) (by decide) col)
    _ (col_incidence s b (j := 10) (by decide) (by decide) col)
    _ (pt_incidence s b (j := 15) (by decide) (by decide) dist)
    _ (pt_incidence s b (j := 30) (by decide) (by decide) dist) ok
  exact ⟨Classical.byContradiction (fun no => x (unused no)),
    Classical.byContradiction (fun no => y (unused no)),
    Classical.byContradiction (fun no => z (unused no)),
    Classical.byContradiction (fun no => t (unused no))⟩

theorem fresh_pending (cov : Covers s) (cl : Clean s) (h : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (cd : c%5 ≠ d%5)
    (lim : Bound s M) (live : Valid s b (board (s.a 15) (s.a 30) c d d))
    (hf : Allowed false F) (hg : Allowed false G)
    (pd : Padded s b (board (s.a 15) (s.a 30) c d d) F G) :
    fresh s b (board (s.a 15) (s.a 30) c d d) ∈ lastSeven := by
  obtain ⟨col,dist⟩ := layout (m := false) ne cd cd (by simp)
  have off : ∀ i ∈ [s.a 15,s.a 30], ∀ a, ¬CellUse s b i a 3 7 := by
    obtain ⟨x,y⟩ := core_digits h
    intro i hi a
    apply split_no_row cl h ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> assumption
  obtain ⟨p,q⟩ := prune_both cov cl h ne lim live hf hg pd
  have x := cut_cases _ (fresh_column s b (.inl rfl) col off)
    _ (fresh_column s b (.inr rfl) col off) _ (fresh_point s b (.inl rfl) dist)
    _ (fresh_point s b (.inr rfl) dist)
  have m := x.resolve_left (fun z => smallSeven_blank z F G M hf hg p)
  exact (restrict_grid (r := fresh s b _) (u := allocate F G 11) m ⟨F,G,M,hf,hg,rfl,q⟩).1

noncomputable def usual (s : Family) (b : Int) (i : Cell) := 6-(useAt s b i 5 + useAt s b i 10 +
  useAt s b i 15 + useAt s b i 30)

theorem distinct_seven (s : Family) (b : Int) (off : ∀ i ∈ [P.a,P.b,P.c,P.d],
    ¬CellUse s b i.row i.col 3 7)
    (orig : actual s b P ∈ lastSeven) (new : fresh s b P ∈ lastSeven) : Literal s b P := by
  have le (i : Cell) : usual s b i ≤ freshSize s b i := by
    have := kept_le s b i 5; have := kept_le s b i 10
    have := kept_le s b i 15; have := kept_le s b i 30
    unfold usual freshSize; omega
  have eq (i : Cell) (hi : i ∈ [P.a,P.b,P.c,P.d]) : usual s b i = freshSize s b i := by
    have a : usual s b P.a + usual s b P.b + usual s b P.c + usual s b P.d = 18 :=
      last_size _ orig
    have z : freshSize s b P.a + freshSize s b P.b + freshSize s b P.c + freshSize s b P.d = 18 :=
      last_size _ new
    have := le P.a; have := le P.b; have := le P.c; have := le P.d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> omega
  intro i hi
  have all (j k : Nat) (x : CellUse s b i.row i.col j 7)
      (y : CellUse s b i.row i.col k 7) (lt : k < j) :
      s.a (k*7)%7 ≠ s.a (j*7)%7 := by
    intro bad
    have no : ¬uniqueUse s b i.row i.col j 7 := fun a => a.2 rfl k lt y bad
    have gap : present s b i j < useAt s b i j := by simp [present,useAt,bit,x,no]
    have p := x.2.1
    have q := y.2.1
    simp [cellTags] at p q
    have nt : j ≠ 3 := by rintro rfl; exact off i hi x
    have e : j = 5 ∨ j = 10 ∨ j = 15 ∨ j = 30 := by omega
    have h := eq i hi
    unfold usual freshSize at h
    have small (u) : useAt s b i u ≤ 1 := bit_le _
    have := small 5; have := small 10; have := small 15; have := small 30
    have := kept_le s b i 5; have := kept_le s b i 10
    have := kept_le s b i 15; have := kept_le s b i 30
    rcases e with rfl|rfl|rfl|rfl <;> omega
  intro j k x y ne
  rcases Nat.lt_or_ge k j with lt|lt
  · exact Ne.symm (all j k x y lt)
  exact all k j y x (by omega)

end NDCSGeneral.Q3.Pure
