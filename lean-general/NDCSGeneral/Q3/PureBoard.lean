import NDCSGeneral.Q3.PureActual

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {s : Family} {b r z c d : Int} {P : Board} {M : Nat} {F G : Choice} {j : Nat}

noncomputable def useAt (s : Family) (b : Int) (i : Cell) (j : Nat) :=
  bit (CellUse s b i.row i.col j 7)

noncomputable def incidence (s : Family) (b : Int) (P : Board) (j : Nat) : Vec :=
  ⟨useAt s b P.a j,useAt s b P.b j,useAt s b P.c j,useAt s b P.d j⟩

theorem col_incidence (s : Family) (b : Int) (hj : 5 ∣ j) (nr : ¬3 ∣ j)
    (col : Columns false (board r z c d d)) : incidence s b (board r z c d d) j ∈ cols := by
  have eq (i : Int) : useAt s b ⟨r,i⟩ j = useAt s b ⟨z,i⟩ j := by simp [useAt,CellUse,nr]
  have test (i : Int) : useAt s b ⟨r,i⟩ j = 0 ∨ useAt s b ⟨r,i⟩ j = 1 := by
    unfold useAt bit; split <;> simp
  have excl (a : useAt s b ⟨r,c⟩ j = 1) (g : useAt s b ⟨r,d⟩ j = 1) : False := by
    simp [useAt,bit] at a g
    exact col.1 (cell_column_unique a g hj)
  simp only [incidence,board,←eq]
  rcases test c with u|u <;> rcases test d with v|v
  · rw [u,v]; decide
  · rw [u,v]; decide
  · rw [u,v]; decide
  exact (excl u v).elim

theorem pt_incidence (s : Family) (b : Int) (hj : 5 ∣ j) (hr : 3 ∣ j) (dist : Distinct P) :
    incidence s b P j ∈ pts := by
  obtain ⟨x,hx,a,g,k,l⟩ := point_slot s b dist hj hr 7
  have possible : ∀ y ∈ spots, ∀ i j u v : Nat, i ≤ y.a → j ≤ y.b → u ≤ y.c → v ≤ y.d →
      Vec.mk i j u v ∈ pts := by
    intro y m i j u v
    simp [spots] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [pts,spots,nilVec] <;> omega
  exact possible x hx _ _ _ _ (slot_bit a) (slot_bit g) (slot_bit k) (slot_bit l)

noncomputable def actual (s : Family) (b : Int) (P : Board) :=
  cut (incidence s b P 5) (incidence s b P 10) (incidence s b P 15) (incidence s b P 30)

theorem copies_seven (off : ∀ u, more s b r u = 0) (c : Int) :
    copies cellTags (CellUse s b r c) 7 ≤ bit (s.mem 7) + Cells.col s b r c 7 := by
  let V := fun j => CellUse s b r c j 7
  have eq : copies cellTags (CellUse s b r c) 7 =
      bit (V 1) + bit (V 3) + Cells.col s b r c 7 := by
    have cons (k : Nat) (L : List Nat) :
        Sieve.count (k::L) V = bit (V k) + Sieve.count L V := by
      by_cases h : V k <;> simp [Sieve.count,h,bit,Nat.add_comm]
    change Sieve.count [1,3,5,10,15,30] V = _
    simp only [cons,show Sieve.count [] V = 0 by rfl,Nat.add_zero,Cells.col,V,Nat.add_assoc]
  have sub : V 3 → Extra s b r 7 := fun h => ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have a : bit (V 3) ≤ more s b r 7 := bit_mono sub
  have g : bit (V 1) ≤ bit (s.mem 7) := bit_mono fun h => h.2.2.1
  rw [off] at a
  omega

theorem flexible_demand (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) {i : Cell} (sur : Survives s b i.row i.col)
    (off : ∀ u, more s b i.row u = 0) (e : Vec → Nat) (pd : ∀ n, plain s b i n ≤ midway F G e n)
    (a : Nat) (ha : 1 ≤ a) (loss : bit (s.mem 7) + Cells.col s b i.row i.col 7 + a ≤ 7) :
    rowDemand a (midway F G e) M := by
  have cap (n) : copies cellTags (CellUse s b i.row i.col) n ≤ midway F G e n := by
    apply Nat.le_trans (single_use ..)
    rw [profile,off,Nat.add_zero]; exact pd _
  have := copies_seven off i.col
  apply retained_cell cov cl hb h sur lim cap ha <;> omega

theorem global_seven (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) (v : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (p : Padded s b P F G) : s.mem 7 := by
  apply Classical.byContradiction
  intro no
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Vec → Nat)
      (hx : e (F 7) ≤ 5) (hy : e (G 7) ≤ 5) (pd : ∀ n, plain s b i n ≤ midway F G e n) :
      rowDemand (7-avg (e (F 7)) (e (G 7))+1) (midway F G e) M := by
    have l := pd 7
    unfold plain midway avg at l
    apply flexible_demand cov cl hb h lim (v i hi) (empty _ hi) e pd
    · omega
    simp only [bit,if_neg no,avg]
    omega
  obtain ⟨a,c',d',e⟩ := option_bound (hf 7)
  obtain ⟨f,g,i,j'⟩ := option_bound (hg 7)
  exact emptySeven_blank (empty_cases _ (hf 7) _ (hg 7)) F G M hf hg
    ⟨cell (i := P.a) (by simp) Vec.a a f (fun n => (p n).1),
     cell (i := P.b) (by simp) Vec.b c' g (fun n => (p n).2.1),
     cell (i := P.c) (by simp) Vec.c d' i (fun n => (p n).2.2.1),
     cell (i := P.d) (by simp) Vec.d e j' (fun n => (p n).2.2.2)⟩

theorem actual_demand (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) (v : Valid s b P) (empty : Vacant s b P)
    (p : Padded s b P F G) : Demand (actual s b P) F G M := by
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Vec → Nat)
      (pd : ∀ n, plain s b i n ≤ midway F G e n) :
      rowDemand (6-Cells.col s b i.row i.col 7) (midway F G e) M := by
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have := bit_le (s.mem 7)
    apply flexible_demand cov cl hb h lim (v i hi) (empty _ hi) e pd <;> omega
  exact ⟨cell (i := P.a) (by simp) Vec.a (fun n => (p n).1),
     cell (i := P.b) (by simp) Vec.b (fun n => (p n).2.1),
     cell (i := P.c) (by simp) Vec.c (fun n => (p n).2.2.1),
     cell (i := P.d) (by simp) Vec.d (fun n => (p n).2.2.2)⟩

end NDCSGeneral.Q3.Grid
