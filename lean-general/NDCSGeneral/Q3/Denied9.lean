import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges0
import NDCSGeneral.Q3.Ranges1
import NDCSGeneral.Q3.Ranges2
import NDCSGeneral.Q3.Ranges3
import NDCSGeneral.Q3.Ranges4
import NDCSGeneral.Q3.Ranges5
import NDCSGeneral.Q3.Ranges6
import NDCSGeneral.Q3.Ranges7
import NDCSGeneral.Q3.Ranges8
import NDCSGeneral.Q3.Ranges9
import NDCSGeneral.Q3.Ranges10
import NDCSGeneral.Q3.Ranges11
import NDCSGeneral.Q3.Ranges12
import NDCSGeneral.Q3.Ranges13

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246653111153 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked246653111153 := by
  intro m
  simp only [blocked246653111153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide40 (by decide +kernel) (by decide +kernel) h

theorem denied336611351135 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked336611351135 := by
  intro m
  simp only [blocked336611351135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide21 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide15 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide12 (by decide +kernel) (by decide +kernel) h

theorem denied336611351144 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,4,4⟩) :
    v ∉ blocked336611351144 := by
  intro m
  simp only [blocked336611351144,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide14 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide9 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide8 (by decide +kernel) (by decide +kernel) h

theorem denied336611351153 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,5,3⟩) :
    v ∉ blocked336611351153 := by
  intro m
  simp only [blocked336611351153,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide27 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide23 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide19 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide18 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide17 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide10 (by decide +kernel) (by decide +kernel) h

theorem denied336611353511 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,5,1,1⟩) :
    v ∉ blocked336611353511 := by
  intro m
  simp only [blocked336611353511,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide37 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide36 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide35 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide33 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide32 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide29 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide28 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide26 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide24 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide20 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide16 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide11 (by decide +kernel) (by decide +kernel) h

theorem denied336611355311 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨5,3,1,1⟩) :
    v ∉ blocked336611355311 := by
  intro m
  simp only [blocked336611355311,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide34 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide31 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide30 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide25 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide22 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide13 (by decide +kernel) (by decide +kernel) h

theorem denied336634121135 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked336634121135 := by
  intro m
  simp only [blocked336634121135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact Next.exclude Next.wide7 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide6 (by decide +kernel) (by decide +kernel) h

theorem denied336635111135 {v : Vec} (h : Branch ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,3,5⟩) :
    v ∉ blocked336635111135 := by
  intro m
  simp only [blocked336635111135,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide5 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide4 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide2 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
