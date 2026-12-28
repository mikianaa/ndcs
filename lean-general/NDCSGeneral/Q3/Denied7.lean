import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges21
import NDCSGeneral.Q3.Ranges22
import NDCSGeneral.Q3.Ranges23
import NDCSGeneral.Q3.Ranges24
import NDCSGeneral.Q3.Ranges25
import NDCSGeneral.Q3.Ranges26
import NDCSGeneral.Q3.Ranges27
import NDCSGeneral.Q3.Ranges28

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246635111144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246635111144 := by
  intro m
  simp only [blocked246635111144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide82 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide81 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide80 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide79 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide77 (by decide +kernel) (by decide +kernel) h

theorem denied246635111153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246635111153 := by
  intro m
  simp only [blocked246635111153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide84 (by decide +kernel) (by decide +kernel) h

theorem denied246635111234 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,2,3,4⟩) :
    v ∉ blocked246635111234 := by
  intro m
  simp only [blocked246635111234,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide78 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide73 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide72 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide68 (by decide +kernel) (by decide +kernel) h

theorem denied246635111243 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,2,4,3⟩) :
    v ∉ blocked246635111243 := by
  intro m
  simp only [blocked246635111243,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide74 (by decide +kernel) (by decide +kernel) h

theorem denied246635111333 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,3,3,3⟩) :
    v ∉ blocked246635111333 := by
  intro m
  simp only [blocked246635111333,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide65 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide64 (by decide +kernel) (by decide +kernel) h

theorem denied246635112134 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨2,1,3,4⟩) :
    v ∉ blocked246635112134 := by
  intro m
  simp only [blocked246635112134,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide76 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide71 (by decide +kernel) (by decide +kernel) h

theorem denied246635112143 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨2,1,4,3⟩) :
    v ∉ blocked246635112143 := by
  intro m
  simp only [blocked246635112143,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide75 (by decide +kernel) (by decide +kernel) h

theorem denied246635112224 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨2,2,2,4⟩) :
    v ∉ blocked246635112224 := by
  intro m
  simp only [blocked246635112224,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide73 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide69 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide66 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
