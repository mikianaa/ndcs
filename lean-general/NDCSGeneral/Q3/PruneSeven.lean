import NDCSGeneral.Q3.TwentyCasesPerm

namespace NDCSGeneral.Q3.Pure
open DP Sieve Three Grid Cells Twenty

def uniqueUse (s : Family) (b z c : Int) (j u : Nat) :=
  CellUse s b z c j u ∧ (u = 7 → ∀ k, k < j → CellUse s b z c k 7 →
    s.a (k*7)%7 ≠ s.a (j*7)%7)

def cleanCell (s : Family) (b z c : Int) (i : Label) := uniqueUse s b z c i.1 i.2
noncomputable def present (s : Family) (b : Int) (i : Cell) (j : Nat) :=
  bit (uniqueUse s b i.row i.col j 7)
noncomputable def keptVec (s : Family) (b : Int) (P : Board) (j : Nat) :=
  Vec.mk (present s b P.a j) (present s b P.b j) (present s b P.c j) (present s b P.d j)
noncomputable def fresh (s : Family) (b : Int) (P : Board) :=
  Grid.cut (keptVec s b P 5) (keptVec s b P 10) (keptVec s b P 15) (keptVec s b P 30)
noncomputable def freshSize (s : Family) (b : Int) (i : Cell) :=
  6 - (present s b i 5 + present s b i 10 + present s b i 15 + present s b i 30)

variable {s : Family} {b z c d t : Int} {P : Board} {j N : Nat}

theorem prune_grid (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (sur : Survives s b z c) :
    grid (entries cellTags N) requires (digits s) (primes 7 N) (cleanCell s b z c) := by
  apply project_grid (d := Prod.snd) (a := fun i => s.a (i.1*i.2))
  · intro y
    obtain ⟨j,u,_,hu,hs,hy⟩ := cell_cover cov cl hb h lim sur y
    suffices ∃ k, uniqueUse s b z c k u ∧ InClass (s.a (k*u)) u y by
      obtain ⟨k,g,e⟩ := this
      exact ⟨(k,u),entries_mem.mpr ⟨g.1.2.1,hu⟩,g,e⟩
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases g : uniqueUse s b z c j u
      · exact ⟨j,g,hy⟩
      have e : u = 7 := by
        apply Classical.byContradiction
        exact fun no => g ⟨hs,fun eq => (no eq).elim⟩
      subst u
      apply Classical.byContradiction
      intro no
      apply g
      refine ⟨hs,fun _ k lt hk eq => no (ih k lt hk.2.1 hk ?_)⟩
      change y%7 = s.a (k*7)%7
      exact Eq.trans hy eq.symm
  intro i hi hs
  obtain ⟨p,hp,hd⟩ := atom_factor hs.1.1.1.1
  exact ⟨p,row5_support (entries_mem.mp hi).2 hs.1.1 hp hd,hd⟩

theorem fresh_column (s : Family) (b : Int) (hj : j = 5 ∨ j = 10)
    (hc : Columns false (board z t c d d))
    (off : ∀ i ∈ [z,t], ∀ a, ¬ CellUse s b i a 3 7) :
    keptVec s b (board z t c d d) j ∈ cols := by
  have eq (a : Int) : present s b ⟨z,a⟩ j = present s b ⟨t,a⟩ j := by
    have move (i k : Int) (hi : i ∈ [z,t]) (hk : k ∈ [z,t]) (g : uniqueUse s b i a j 7) :
        uniqueUse s b k a j 7 := by
      clear hi
      have nr : ¬3 ∣ j := by omega
      refine ⟨by simpa [CellUse,nr] using g.1,?_⟩
      intro _ q l u
      have m := u.2.1
      simp [cellTags] at m
      have ne : q ≠ 3 := by rintro rfl; exact off _ hk _ u
      have nq : ¬3 ∣ q := by omega
      exact g.2 rfl q l (by simpa [CellUse,nq] using u)
    exact congrArg bit (propext ⟨move z t (by simp) (by simp),move t z (by simp) (by simp)⟩)
  have test (i : Int) : present s b ⟨z,i⟩ j = 0 ∨ present s b ⟨z,i⟩ j = 1 := by
    unfold present bit; split <;> simp
  have excl (a : present s b ⟨z,c⟩ j = 1) (g : present s b ⟨z,d⟩ j = 1) : False := by
    simp [present,bit] at a g
    exact hc.1 (cell_column_unique a.1 g.1 (by omega))
  simp only [keptVec,board,←eq]
  rcases test c with u|u <;> rcases test d with v|v
  · rw [u,v]; decide
  · rw [u,v]; decide
  · rw [u,v]; decide
  exact (excl u v).elim

theorem kept_le (s : Family) (b : Int) (i : Cell) (j : Nat) :
    present s b i j ≤ useAt s b i j := bit_mono fun h => h.1

theorem fresh_point (s : Family) (b : Int) (hj : j = 15 ∨ j = 30) (dist : Distinct P) :
    keptVec s b P j ∈ pts := by
  have sub (x y : Vec) (m : y ∈ pts) (a : x.a ≤ y.a) (b : x.b ≤ y.b)
      (c : x.c ≤ y.c) (d : x.d ≤ y.d) : x ∈ pts := by
    cases x
    simp [pts,nilVec,Grid.spots] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [pts,nilVec,Grid.spots] at * <;> omega
  exact sub _ _ (pt_incidence s b (j := j) (by omega) (by omega) dist)
    (kept_le ..) (kept_le ..) (kept_le ..) (kept_le ..)

theorem fresh_loss {i : Cell} (off : ¬CellUse s b i.row i.col 3 7) :
    2 ≤ freshSize s b i ∧ freshSize s b i ≤ 6 ∧
    copies cellTags (uniqueUse s b i.row i.col) 7 + freshSize s b i ≤ 7 := by
  have bd (j) : present s b i j ≤ 1 := bit_le _
  have zero : present s b i 3 = 0 := by simp [present,bit,uniqueUse,off]
  have cons (j : Nat) (L : Trials) :
      copies (j::L) (uniqueUse s b i.row i.col) 7 =
        present s b i j + copies L (uniqueUse s b i.row i.col) 7 := count_cons .. 
  have := bd 1; have := bd 5; have := bd 10; have := bd 15; have := bd 30
  simp only [cellTags,cons,zero,freshSize,
    show copies [] (uniqueUse s b i.row i.col) 7 = 0 from rfl]
  omega

end NDCSGeneral.Q3.Pure
