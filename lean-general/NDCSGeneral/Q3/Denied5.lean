import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges39
import NDCSGeneral.Q3.Ranges40
import NDCSGeneral.Q3.Ranges41
import NDCSGeneral.Q3.Ranges42
import NDCSGeneral.Q3.Ranges43
import NDCSGeneral.Q3.Ranges44
import NDCSGeneral.Q3.Ranges45
import NDCSGeneral.Q3.Ranges46
import NDCSGeneral.Q3.Ranges47
import NDCSGeneral.Q3.Ranges48
import NDCSGeneral.Q3.Ranges49

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246622331135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246622331135 := by
  intro m
  simp only [blocked246622331135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide148 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide147 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide146 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide145 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide144 (by decide +kernel) (by decide +kernel) h

theorem denied246623231135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246623231135 := by
  intro m
  simp only [blocked246623231135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide143 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide142 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide141 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide140 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide139 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide136 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide135 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide133 (by decide +kernel) (by decide +kernel) h

theorem denied246623231153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246623231153 := by
  intro m
  simp only [blocked246623231153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide138 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide137 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide134 (by decide +kernel) (by decide +kernel) h

theorem denied246624221135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246624221135 := by
  intro m
  simp only [blocked246624221135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide132 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide131 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide129 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide128 (by decide +kernel) (by decide +kernel) h

theorem denied246624221144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246624221144 := by
  intro m
  simp only [blocked246624221144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide127 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide126 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide125 (by decide +kernel) (by decide +kernel) h

theorem denied246624221153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246624221153 := by
  intro m
  simp only [blocked246624221153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide130 (by decide +kernel) (by decide +kernel) h

theorem denied246631331135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246631331135 := by
  intro m
  simp only [blocked246631331135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide124 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide123 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide122 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide121 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide120 (by decide +kernel) (by decide +kernel) h

theorem denied246632231135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246632231135 := by
  intro m
  simp only [blocked246632231135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide119 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide118 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
