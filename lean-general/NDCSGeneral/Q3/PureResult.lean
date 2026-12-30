import NDCSGeneral.Q3.PureEleven

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {s : Family} {b c d : Int} {P : Board} {j : Nat}

theorem unused (h : ¬s.mem (j*7)) : incidence s b P j = nilVec := by
  simp [incidence,useAt,CellUse,h,bit,nilVec]

theorem need_column (s : Family) (b : Int) (dist : Distinct P) (h : actual s b P ∈ pending) :
    s.mem 35 ∨ s.mem 70 := by
  have l := pending_size _ h
  have t : ∀ v ∈ pts, ∀ w ∈ pts,
      let x := cut nilVec nilVec v w
      20 < x.a+x.b+x.c+x.d := by decide +kernel
  apply Classical.byContradiction
  intro no
  have a : ¬s.mem (5*7) := fun k => no (.inl k)
  have e : ¬s.mem (10*7) := fun k => no (.inr k)
  simp only [actual,unused a,unused e] at l
  exact Nat.not_le_of_gt (t _ (pt_incidence s b (j := 15) (by decide) (by decide) dist)
    _ (pt_incidence s b (j := 30) (by decide) (by decide) dist)) l

/-- The vector records multiplicity, without identifying equal prescriptions. -/
def LivePure (s : Family) (b : Int) :=
  s.mem 7 ∧ (s.mem 35 ∨ s.mem 70) ∧
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         c%5 ≠ d%5 ∧ Valid s b P ∧ actual s b P ∈ pending ∧ Needed s b P ∧
         ∃ F G M, Allowed false F ∧ Allowed false G ∧ Padded s b P F G ∧
           Bound s M ∧ Demand (actual s b P) F G M

theorem pure_result (cov : Covers s) (cl : Clean s) (h : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (same : s.a 15%5 = s.a 30%5) : LivePure s b := by
  obtain ⟨r,z⟩ := core_digits h
  obtain ⟨c,d,x,y,cd⟩ := two_live (split_width h ne r)
  let P := board (s.a 15) (s.a 30) c d d
  have copy (i : Int) (hi : Survives s b (s.a 15) i) : Survives s b (s.a 30) i := by
    have m := hi.2.2.2.1 (core15 h)
    exact ⟨z,hi.2.1,hi.2.2.1,fun _ => m,fun _ => same ▸ m⟩
  have v : Valid s b P := by
    intro i m
    simp only [P,board,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact x
    · exact copy c x
    · exact y
    exact copy d y
  obtain ⟨col,dist⟩ := layout (m := false) ne cd cd (by simp)
  obtain ⟨F,G,hf,hg,p⟩ := pad s b col dist
  obtain ⟨M,lim⟩ := s.finite
  have off := split_empty cl h ne v
  have seven := global_seven cov cl h.2.2.1 h.2.2.2.1 lim v off hf hg p
  have live := actual_demand cov cl h.2.2.1 h.2.2.2.1 lim v off p
  have mem : actual s b P ∈ pending := by
    have t := cut_cases _ (col_incidence s b (j := 5) (by decide) (by decide) col)
      _ (col_incidence s b (j := 10) (by decide) (by decide) col)
      _ (pt_incidence s b (j := 15) (by decide) (by decide) dist)
      _ (pt_incidence s b (j := 30) (by decide) (by decide) dist)
    exact t.resolve_left fun a => smallSeven_blank a F G M hf hg live
  have eleven := need_eleven cov cl h.2.2.1 h.2.2.2.1 lim v off hf hg p mem
  exact ⟨seven,need_column s b dist mem,c,d,cd,v,mem,eleven,F,G,M,hf,hg,p,lim,live⟩

end NDCSGeneral.Q3.Grid
