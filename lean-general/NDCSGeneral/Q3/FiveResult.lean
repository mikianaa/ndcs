import NDCSGeneral.Q3.FivePrice

namespace NDCSGeneral.Q3.Three
open Sieve DP

/-- An allocation is fixed across all endpoints, all schedules and all histories. -/
def RowPair (M a b : Nat) (x : Nat → Nat) :=
  (∀ n, x n ≤ 3) ∧ rowDemand a (firstRow x) M ∧ rowDemand b (secondRow x) M

theorem sorted_rows {U : Slots} {M : Nat} {f : Digits} {c d : Int}
    (cov : Bounded5 M U f) (all : ∀ n, repeated U n → 5 ∣ n)
    (lc : live5 f c) (ld : live5 f d) (ne : c%5 ≠ d%5)
    (order : allocated U f d 7 ≤ allocated U f c 7) :
    ∃ x, RowPair M 3 6 x ∨ RowPair M 4 5 x := by
  let x := allocated U f c
  have sum (n : Nat) : x n + allocated U f d n ≤ 3 := row5_sum ne U f n
  have cap (n : Nat) : x n ≤ 3 := Nat.le_trans (Nat.le_add_right ..) (sum n)
  have r (n : Nat) : copies tags5 (row5 U f c) n ≤ firstRow x n := row5_count all f c n
  have s (n : Nat) : copies tags5 (row5 U f d) n ≤ secondRow x n := by
    have := sum n
    have := row5_count all f d n
    unfold secondRow
    omega
  have h : copies tags5 (row5 U f c) 7 ≤ 1+x 7 := r 7
  have k := row5_count all f d 7
  have := sum 7
  change allocated U f d 7 ≤ x 7 at order
  refine ⟨x,?_⟩
  by_cases e : x 7 = 3
  · exact .inl ⟨cap,retained_row cov lc r (by decide) (by decide) (by omega),
      retained_row cov ld s (by decide) (by decide) (by omega)⟩
  exact .inr ⟨cap,retained_row cov lc r (by decide) (by decide) (by omega),
    retained_row cov ld s (by decide) (by decide) (by omega)⟩

theorem five_obstruction (fail : ¬TripleRepeat) :
    ∃ M x, RowPair M 3 6 x ∨ RowPair M 4 5 x := by
  obtain ⟨M,U,f,h,c,_,_,all,_⟩ := only_five fail
  obtain ⟨r,s,hr,hs,ne⟩ := two_live5 f
  have cov : Bounded5 M U f := ⟨h,c⟩
  refine ⟨M,?_⟩
  rcases Nat.le_total (allocated U f s 7) (allocated U f r 7) with l|l
  · exact sorted_rows cov all hr hs ne l
  exact sorted_rows cov all hs hr (Ne.symm ne) l

theorem of_two_prices (small : ∀ M x, ¬RowPair M 3 6 x)
    (balanced : ∀ M x, ¬RowPair M 4 5 x) : TripleRepeat := by
  apply Classical.byContradiction
  intro h
  obtain ⟨M,x,k⟩ := five_obstruction h
  exact k.elim (small M x) (balanced M x)

end NDCSGeneral.Q3.Three
