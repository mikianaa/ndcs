import NDCSGeneral.Q3.ExtraBoard

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

theorem together (s : Family) (cl : Clean s) (_ns : NoSix s) (b : Int) (h : SixCore s b)
    (same : s.a 15%3 = s.a 30%3) : ¬Covers s := by
  intro cov
  have r := (core_digits h).1
  obtain ⟨z,hz,ne⟩ : ∃ z, Row s z ∧ s.a 15%3 ≠ z%3 := by
    have := r h.2.1
    by_cases a : s.a 15%3 = (s.a 3+1)%3
    · exact ⟨s.a 3+2,fun _ => by omega,by omega⟩
    exact ⟨s.a 3+1,fun _ => by omega,a⟩
  have wide := together_width h same hz
  rw [if_neg ne] at wide
  have l := together_width h same r
  rw [if_pos rfl] at l
  change (survivors s b (s.a 15)).length = 1 at l
  obtain ⟨c,e⟩ := List.length_eq_one_iff.mp l
  have sc := ((surv_mem e).2 c (by simp)).2
  have f : Slot s b (s.a 15) 6 5 := ⟨(core30 h).1,(core30 h).2.1,fun _ => same.symm⟩
  have x := sc.2.2.2.1 (core15 h)
  have y := sc.2.2.2.2 f
  have a := h.2.2.2.2.2.2.resolve_left (fun no => no same)
  have p := h.2.2.2.2.1.2.2.2
  have q := h.2.2.2.2.2.1.2.2.2
  have g : ¬Slot s b z 3 5 := fun k => ne (k.2.2 (by decide))
  have j : ¬Slot s b z 6 5 := fun k => ne (same.trans (k.2.2 (by decide)))
  let P : Board := ⟨⟨s.a 15,c⟩,⟨z,c⟩,⟨z,s.a 15⟩,⟨z,s.a 30⟩⟩
  have v : Valid s b P := by
    intro i m
    simp only [P,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact sc
    · exact ⟨hz,sc.2.1,sc.2.2.1,fun t => (g t).elim,fun t => (j t).elim⟩
    · exact ⟨hz,p.1,p.2,fun t => (g t).elim,fun t => (j t).elim⟩
    exact ⟨hz,q.1,q.2,fun t => (g t).elim,fun t => (j t).elim⟩
  have col : Columns true P := ⟨x,y,x,y,fun _ => a⟩
  have dist : Distinct P := ⟨.inl ne,.inl ne,.inl ne,.inr x,.inr y,.inr a⟩
  have off (u) : more s b (s.a 15) u = 0 := by
    have n : ¬Extra s b (s.a 15) u := fun m =>
      row_meets (v := 1) cl m.2 m.1 (.inl (core15 h)) (Nat.gcd_one_right _)
    simp [more,bit,n]
  exact wide_board cov cl h.2.2.1 h.2.2.2.1 v col dist off wide wide wide

end NDCSGeneral.Q3.Grid
