import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges92
import NDCSGeneral.Q3.Ranges93
import NDCSGeneral.Q3.Ranges94
import NDCSGeneral.Q3.Ranges95
import NDCSGeneral.Q3.Ranges96
import NDCSGeneral.Q3.Ranges97
import NDCSGeneral.Q3.Ranges99
import NDCSGeneral.Q3.Ranges100
import NDCSGeneral.Q3.Ranges101
import NDCSGeneral.Q3.Ranges102
import NDCSGeneral.Q3.Ranges103
import NDCSGeneral.Q3.Ranges104
import NDCSGeneral.Q3.Ranges105
import NDCSGeneral.Q3.Ranges106
import NDCSGeneral.Q3.Ranges107
import NDCSGeneral.Q3.Ranges108
import NDCSGeneral.Q3.Ranges109
import NDCSGeneral.Q3.Ranges110
import NDCSGeneral.Q3.Ranges111
import NDCSGeneral.Q3.Ranges113
import NDCSGeneral.Q3.Ranges114
import NDCSGeneral.Q3.Ranges115
import NDCSGeneral.Q3.Ranges116
import NDCSGeneral.Q3.Ranges118
import NDCSGeneral.Q3.Ranges119
import NDCSGeneral.Q3.Ranges120
import NDCSGeneral.Q3.Ranges121
import NDCSGeneral.Q3.Ranges122
import NDCSGeneral.Q3.Ranges123
import NDCSGeneral.Q3.Ranges125
import NDCSGeneral.Q3.Ranges126
import NDCSGeneral.Q3.Ranges127
import NDCSGeneral.Q3.Ranges128
import NDCSGeneral.Q3.Ranges129

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246611352323 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,3,2,3⟩) :
    v ∉ blocked246611352323 := by
  intro m
  simp only [blocked246611352323,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide347 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide339 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide313 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide309 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide285 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide279 (by decide +kernel) (by decide +kernel) h

theorem denied246611352332 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,3,3,2⟩) :
    v ∉ blocked246611352332 := by
  intro m
  simp only [blocked246611352332,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide345 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide308 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide282 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide278 (by decide +kernel) (by decide +kernel) h

theorem denied246611352422 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,4,2,2⟩) :
    v ∉ blocked246611352422 := by
  intro m
  simp only [blocked246611352422,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide384 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide378 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide376 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide368 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide362 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide350 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide344 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide326 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide306 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide293 (by decide +kernel) (by decide +kernel) h

theorem denied246611353133 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,1,3,3⟩) :
    v ∉ blocked246611353133 := by
  intro m
  simp only [blocked246611353133,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide339 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide333 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide322 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide313 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide304 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide281 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h

theorem denied246611353223 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,2,2,3⟩) :
    v ∉ blocked246611353223 := by
  intro m
  simp only [blocked246611353223,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide346 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide309 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide281 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h

theorem denied246611353232 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,2,3,2⟩) :
    v ∉ blocked246611353232 := by
  intro m
  simp only [blocked246611353232,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide345 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide308 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide287 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide281 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h

theorem denied246611353313 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,3,1,3⟩) :
    v ∉ blocked246611353313 := by
  intro m
  simp only [blocked246611353313,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide388 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide375 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide363 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide358 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide347 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide343 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide331 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide319 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide315 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide309 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide302 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide291 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide279 (by decide +kernel) (by decide +kernel) h

theorem denied246611353322 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,3,2,2⟩) :
    v ∉ blocked246611353322 := by
  intro m
  simp only [blocked246611353322,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide345 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide308 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide281 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
