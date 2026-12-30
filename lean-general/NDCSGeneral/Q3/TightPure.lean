import NDCSGeneral.Q3.AdaptiveBound

namespace NDCSGeneral.Q3.Seven
open Grid Twenty Cells

def TightPure (s : Family) (b : Int) :=
  s.mem 7 ∧ s.mem 35 ∧ s.mem 70 ∧ s.mem 105 ∧ s.mem 210 ∧
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         c%5 ≠ d%5 ∧ Valid s b P ∧ Pure.Literal s b P ∧ Pure.Losses s b P ∧
         Needed s b P ∧ ∃ F G M, Allowed false F ∧ Allowed false G ∧ Padded s b P F G ∧
           Bound s M ∧ Demand (actual s b P) F G M ∧
           Twenty.Remaining (actual s b P) (allocate F G 11) ∧
           AllNeed (actual s b P) F G M ∧ Pure.AllAdaptive (actual s b P) F G M ∧
           Pure.Weighted (actual s b P) F G M

theorem tighten {s : Family} {b : Int} (cov : Covers s) (cl : Clean s)
    (h : SixCore s b) (ne : s.a 15%3 ≠ s.a 30%3) (live : LivePure s b) : TightPure s b := by
  obtain ⟨sv,_,c,d,cd,v,m,el,F,G,M,hf,hg,p,lim,old⟩ := live
  obtain ⟨col,dist⟩ := layout (m := false) ne cd cd (by simp)
  have off := split_empty cl h ne v
  have need := all_need cov cl h.2.2.1 h.2.2.2.1 lim v off hf hg p
  have rem := restrict_grid (u := allocate F G 11) m ⟨F,G,M,hf,hg,rfl,need⟩
  have new := Pure.fresh_pending cov cl h ne cd lim v hf hg p
  have lit := Pure.distinct_seven s b (fun i hi => split_no_row cl h ne (v i hi).1) rem.1 new
  have eleven := Pure.four_digits cov cl h.2.2.1 h.2.2.2.1 lim v off hf hg p m
  obtain ⟨a,g,j,k⟩ := Pure.live_slots s b col dist rem.1
  exact ⟨sv,a,g,j,k,c,d,cd,v,lit,eleven,el,F,G,M,hf,hg,p,lim,old,rem,need,Pure.adaptive need,
    Pure.weighted hf hg (Pure.adaptive need)⟩

end NDCSGeneral.Q3.Seven
