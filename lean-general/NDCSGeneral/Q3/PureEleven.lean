import NDCSGeneral.Q3.PureUnion

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {s : Family} {b : Int} {P : Board} {M : Nat} {F G : Choice}

theorem skip_small {u v : Nat → Nat} (cap : ∀ n, u n ≤ v n) (low : u 11+u 77 ≤ 3)
    (r m : Nat) : thin plan (rowScore r plan u) (strip 7 (262137+m)) 0 1 ≤
      thin plan (skip11 (rowScore r plan v)) (strip 7 (262137+m)) 0 1 := by
  have mono (p j n) (ne : 11 < p) :
      rowScore r plan u p j n ≤ skip11 (rowScore r plan v) p j n := by
    rw [skip11,if_neg (Nat.ne_of_gt ne)]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.add_le_add (cap _) (cap _)))) _)
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (cap _))) _)
  have go (X : Trials) (h : ∀ p ∈ X, 11 < p) (j d : Nat) :
      thin plan (rowScore r plan u) X j d ≤ thin plan (skip11 (rowScore r plan v)) X j d := by
    induction X generalizing j d with
    | nil => exact Nat.le_refl _
    | cons p X ih =>
      specialize ih (fun q l => h q (List.mem_cons_of_mem _ l))
      rw [thin,thin]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (mono _ _ _
        (h p (by simp)))) (ih ..)) (ih ..)) (Nat.mul_le_mul_left _ (ih ..))
  rw [show 262137+m=4+(262133+m) by omega,past_eleven,thin,thin]
  have e : rowScore r plan u 11 0 (1*11) = 0 := by
    change 1*(2*(1*(u 11+u 77))-6)+(r-1)*(2*(1*u 11)-6) = 0
    rw [Nat.sub_eq_zero_of_le (show 2*(1*(u 11+u 77)) ≤ 6 by omega),
      Nat.sub_eq_zero_of_le (show 2*(1*u 11) ≤ 6 by omega)]
    simp
  rw [e,Nat.zero_mul]
  specialize go (strip 11 (262133+m)) (fun p h => (strip_mem.mp h).1)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le _) (go ..))
    (go ..)) (Nat.mul_le_mul_left _ (go ..))

noncomputable def sizeAt (s : Family) (b : Int) (i : Cell) :=
  copies cellTags (CellUse s b i.row i.col)

def Needed (s : Family) (b : Int) (P : Board) :=
  ∃ i ∈ [P.a,P.b,P.c,P.d], 4 ≤ sizeAt s b i 11 + sizeAt s b i 77

theorem need_eleven (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) (v : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (p : Padded s b P F G)
    (m : actual s b P ∈ pending) : Needed s b P := by
  apply Classical.byContradiction
  intro no
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Vec → Nat)
      (pd : ∀ n, plain s b i n ≤ midway F G e n) :
      LateRow (6-Cells.col s b i.row i.col 7) (midway F G e) (262137+M) := by
    have cap (n) : sizeAt s b i n ≤ midway F G e n := by
      apply Nat.le_trans (single_use ..)
      rw [profile,empty i hi,Nat.add_zero]; exact pd _
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have := bit_le (s.mem 7)
    have := copies_seven (empty i hi) i.col
    have row : rowDemand (6-Cells.col s b i.row i.col 7) (sizeAt s b i) M := by
      unfold sizeAt
      apply retained_cell cov cl hb h (v i hi) lim (fun n => Nat.le_refl _) <;> omega
    have small : sizeAt s b i 11 + sizeAt s b i 77 ≤ 3 :=
      Nat.le_of_not_gt fun z => no ⟨i,hi,z⟩
    exact Nat.le_trans (single_thin row (n := 262137+M) (by omega) (valid_plan _ _))
      (skip_small cap small _ M)
  exact pending_blank m F G M hf hg
    ⟨cell (i := P.a) (by simp) Vec.a (fun n => (p n).1),
     cell (i := P.b) (by simp) Vec.b (fun n => (p n).2.1),
     cell (i := P.c) (by simp) Vec.c (fun n => (p n).2.2.1),
     cell (i := P.d) (by simp) Vec.d (fun n => (p n).2.2.2)⟩

end NDCSGeneral.Q3.Grid
