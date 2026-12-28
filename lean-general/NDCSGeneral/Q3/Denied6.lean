import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges27
import NDCSGeneral.Q3.Ranges28
import NDCSGeneral.Q3.Ranges29
import NDCSGeneral.Q3.Ranges30
import NDCSGeneral.Q3.Ranges31
import NDCSGeneral.Q3.Ranges32
import NDCSGeneral.Q3.Ranges33
import NDCSGeneral.Q3.Ranges34
import NDCSGeneral.Q3.Ranges35
import NDCSGeneral.Q3.Ranges36
import NDCSGeneral.Q3.Ranges37
import NDCSGeneral.Q3.Ranges38
import NDCSGeneral.Q3.Ranges39

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246632231153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246632231153 := by
  intro m
  simp only [blocked246632231153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide117 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide116 (by decide +kernel) (by decide +kernel) h

theorem denied246633131135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246633131135 := by
  intro m
  simp only [blocked246633131135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide115 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide114 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide113 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide112 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide111 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide109 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide105 (by decide +kernel) (by decide +kernel) h

theorem denied246633131153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246633131153 := by
  intro m
  simp only [blocked246633131153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide110 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide108 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide107 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide106 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide104 (by decide +kernel) (by decide +kernel) h

theorem denied246633221135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246633221135 := by
  intro m
  simp only [blocked246633221135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide103 (by decide +kernel) (by decide +kernel) h

theorem denied246634121135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246634121135 := by
  intro m
  simp only [blocked246634121135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide100 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide98 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide96 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide93 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide90 (by decide +kernel) (by decide +kernel) h

theorem denied246634121144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246634121144 := by
  intro m
  simp only [blocked246634121144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide88 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide87 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide86 (by decide +kernel) (by decide +kernel) h

theorem denied246634121153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246634121153 := by
  intro m
  simp only [blocked246634121153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide102 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide101 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide99 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide97 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide95 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide94 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide92 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide91 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide89 (by decide +kernel) (by decide +kernel) h

theorem denied246635111135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246635111135 := by
  intro m
  simp only [blocked246635111135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide85 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide83 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
