import NDCSGeneral.Q3.NextExclude
import NDCSGeneral.Q3.Canonical
import NDCSGeneral.Q3.Ranges91
import NDCSGeneral.Q3.Ranges92
import NDCSGeneral.Q3.Ranges93
import NDCSGeneral.Q3.Ranges94
import NDCSGeneral.Q3.Ranges95
import NDCSGeneral.Q3.Ranges96
import NDCSGeneral.Q3.Ranges97
import NDCSGeneral.Q3.Ranges98
import NDCSGeneral.Q3.Ranges99
import NDCSGeneral.Q3.Ranges100
import NDCSGeneral.Q3.Ranges101
import NDCSGeneral.Q3.Ranges102
import NDCSGeneral.Q3.Ranges103
import NDCSGeneral.Q3.Ranges104
import NDCSGeneral.Q3.Ranges105
import NDCSGeneral.Q3.Ranges106
import NDCSGeneral.Q3.Ranges107
import NDCSGeneral.Q3.Ranges109
import NDCSGeneral.Q3.Ranges110
import NDCSGeneral.Q3.Ranges111
import NDCSGeneral.Q3.Ranges112
import NDCSGeneral.Q3.Ranges113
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
import NDCSGeneral.Q3.Ranges128
import NDCSGeneral.Q3.Ranges129
import NDCSGeneral.Q3.Ranges130

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem denied246611353331 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,3,3,1⟩) :
    v ∉ blocked246611353331 := by
  intro m
  simp only [blocked246611353331,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide389 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide372 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide356 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide345 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide330 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide318 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide308 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide301 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide289 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide282 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide278 (by decide +kernel) (by decide +kernel) h

theorem denied246611353412 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,4,1,2⟩) :
    v ∉ blocked246611353412 := by
  intro m
  simp only [blocked246611353412,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact Next.exclude Next.wide378 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide370 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide334 (by decide +kernel) (by decide +kernel) h

theorem denied246611353421 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,4,2,1⟩) :
    v ∉ blocked246611353421 := by
  intro m
  simp only [blocked246611353421,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide385 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide368 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide362 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide353 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide337 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide327 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide293 (by decide +kernel) (by decide +kernel) h

theorem denied246611354222 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨4,2,2,2⟩) :
    v ∉ blocked246611354222 := by
  intro m
  simp only [blocked246611354222,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide387 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide381 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide377 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide372 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide366 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide362 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide356 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide349 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide346 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide339 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide334 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide329 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide322 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide317 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide313 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide310 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide303 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide299 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide293 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide292 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide290 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide286 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide280 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide276 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide275 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide274 (by decide +kernel) (by decide +kernel) h

theorem denied246611354312 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨4,3,1,2⟩) :
    v ∉ blocked246611354312 := by
  intro m
  simp only [blocked246611354312,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide391 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide374 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide363 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide357 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide340 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide334 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide332 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide323 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide320 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide314 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide310 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide303 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide299 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide290 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide284 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide277 (by decide +kernel) (by decide +kernel) h

theorem denied246611354321 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨4,3,2,1⟩) :
    v ∉ blocked246611354321 := by
  intro m
  simp only [blocked246611354321,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide389 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide372 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide362 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide356 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide348 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide340 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide329 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide314 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide311 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide300 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide289 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide283 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide277 (by decide +kernel) (by decide +kernel) h

theorem denied246611354411 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨4,4,1,1⟩) :
    v ∉ blocked246611354411 := by
  intro m
  simp only [blocked246611354411,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl
  · exact Next.exclude Next.wide378 (by decide +kernel) (by decide +kernel) h

theorem denied246611355311 {v : Vec} (h : Branch ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ v ⟨5,3,1,1⟩) :
    v ∉ blocked246611355311 := by
  intro m
  simp only [blocked246611355311,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Next.exclude Next.wide386 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide380 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide369 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide365 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide351 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide340 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide335 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide323 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide314 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide303 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide294 (by decide +kernel) (by decide +kernel) h
  · exact Next.exclude Next.wide277 (by decide +kernel) (by decide +kernel) h

end NDCSGeneral.Q3.Ten
