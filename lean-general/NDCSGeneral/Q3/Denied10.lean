import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges0
import NDCSGeneral.Q3.Ranges1

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied336635111153 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked336635111153 := by
  intro m
  simp only [blocked336635111153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide3 (by decide +kernel) (by decide +kernel) h

theorem denied336644111135 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked336644111135 := by
  intro m
  simp only [blocked336644111135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide1 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide0 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
