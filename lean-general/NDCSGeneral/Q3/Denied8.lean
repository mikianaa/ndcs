import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges12
import NDCSGeneral.Q3.Ranges13
import NDCSGeneral.Q3.Ranges14
import NDCSGeneral.Q3.Ranges15
import NDCSGeneral.Q3.Ranges16
import NDCSGeneral.Q3.Ranges17
import NDCSGeneral.Q3.Ranges18
import NDCSGeneral.Q3.Ranges19
import NDCSGeneral.Q3.Ranges20
import NDCSGeneral.Q3.Ranges21
import NDCSGeneral.Q3.Ranges22
import NDCSGeneral.Q3.Ranges23
import NDCSGeneral.Q3.Ranges24

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246635112242 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨2,2,4,2⟩) :
    v ∉ blocked246635112242 := by
  intro m
  simp only [blocked246635112242,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide74 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide70 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide67 (by decide +kernel) (by decide +kernel) h

theorem denied246642221135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,2,2,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246642221135 := by
  intro m
  simp only [blocked246642221135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide63 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide62 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide61 (by decide +kernel) (by decide +kernel) h

theorem denied246643121135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246643121135 := by
  intro m
  simp only [blocked246643121135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide60 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide58 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide55 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide53 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide51 (by decide +kernel) (by decide +kernel) h

theorem denied246643121153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246643121153 := by
  intro m
  simp only [blocked246643121153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide59 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide57 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide56 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide54 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide52 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide50 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide49 (by decide +kernel) (by decide +kernel) h

theorem denied246644111135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246644111135 := by
  intro m
  simp only [blocked246644111135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide48 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide47 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide45 (by decide +kernel) (by decide +kernel) h

theorem denied246644111144 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked246644111144 := by
  intro m
  simp only [blocked246644111144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide43 (by decide +kernel) (by decide +kernel) h

theorem denied246644111153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246644111153 := by
  intro m
  simp only [blocked246644111153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide46 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide44 (by decide +kernel) (by decide +kernel) h

theorem denied246653111135 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked246653111135 := by
  intro m
  simp only [blocked246653111135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide42 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide41 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide39 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide38 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
