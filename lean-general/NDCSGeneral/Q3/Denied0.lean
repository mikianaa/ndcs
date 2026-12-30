import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges92
import NDCSGeneral.Q3.Ranges93
import NDCSGeneral.Q3.Ranges96
import NDCSGeneral.Q3.Ranges98
import NDCSGeneral.Q3.Ranges99
import NDCSGeneral.Q3.Ranges101
import NDCSGeneral.Q3.Ranges102
import NDCSGeneral.Q3.Ranges104
import NDCSGeneral.Q3.Ranges105
import NDCSGeneral.Q3.Ranges107
import NDCSGeneral.Q3.Ranges108
import NDCSGeneral.Q3.Ranges109
import NDCSGeneral.Q3.Ranges111
import NDCSGeneral.Q3.Ranges112
import NDCSGeneral.Q3.Ranges113
import NDCSGeneral.Q3.Ranges114
import NDCSGeneral.Q3.Ranges115
import NDCSGeneral.Q3.Ranges116
import NDCSGeneral.Q3.Ranges117
import NDCSGeneral.Q3.Ranges118
import NDCSGeneral.Q3.Ranges119
import NDCSGeneral.Q3.Ranges120
import NDCSGeneral.Q3.Ranges121
import NDCSGeneral.Q3.Ranges122
import NDCSGeneral.Q3.Ranges123
import NDCSGeneral.Q3.Ranges124
import NDCSGeneral.Q3.Ranges125
import NDCSGeneral.Q3.Ranges126
import NDCSGeneral.Q3.Ranges127
import NDCSGeneral.Q3.Ranges129
import NDCSGeneral.Q3.Ranges130

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246611351234 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,2,3,4⟩) :
    v ∉ blocked246611351234 := by
  intro m
  simp only [blocked246611351234,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide382 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide367 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide338 (by decide +kernel) (by decide +kernel) h

theorem denied246611351243 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,2,4,3⟩) :
    v ∉ blocked246611351243 := by
  intro m
  simp only [blocked246611351243,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide383 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide379 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide364 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide354 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide333 (by decide +kernel) (by decide +kernel) h

theorem denied246611351333 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,3,3,3⟩) :
    v ∉ blocked246611351333 := by
  intro m
  simp only [blocked246611351333,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide339 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide333 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide322 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide321 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide313 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide304 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide296 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide288 (by decide +kernel) (by decide +kernel) h

theorem denied246611352134 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,1,3,4⟩) :
    v ∉ blocked246611352134 := by
  intro m
  simp only [blocked246611352134,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide382 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide373 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide367 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide336 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide325 (by decide +kernel) (by decide +kernel) h

theorem denied246611352143 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,1,4,3⟩) :
    v ∉ blocked246611352143 := by
  intro m
  simp only [blocked246611352143,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide383 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide379 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide364 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide352 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide333 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide324 (by decide +kernel) (by decide +kernel) h

theorem denied246611352224 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,2,2,4⟩) :
    v ∉ blocked246611352224 := by
  intro m
  simp only [blocked246611352224,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide388 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide373 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide360 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide342 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide325 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide315 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide307 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide297 (by decide +kernel) (by decide +kernel) h

theorem denied246611352233 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,2,3,3⟩) :
    v ∉ blocked246611352233 := by
  intro m
  simp only [blocked246611352233,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide371 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide361 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide355 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide346 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide339 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide328 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide313 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide312 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide298 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide281 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h

theorem denied246611352242 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨2,2,4,2⟩) :
    v ∉ blocked246611352242 := by
  intro m
  simp only [blocked246611352242,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide390 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide359 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide341 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide324 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide316 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide305 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide295 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
