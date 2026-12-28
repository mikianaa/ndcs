import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.Batch44463511
import NDCSGeneral.Q3.Batch44464411
import NDCSGeneral.Q3.Batch44465311

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits44463511 (h : Branch ⟨4,4,4,6⟩ ⟨3,5,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨4,4,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact False.elim (exclude ok44463511_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok44463511_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok44463511_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok44463511_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok44463511_4 (members h).2.1 p4 h)
  · exact False.elim (exclude ok44463511_5 (members h).2.1 p5 h)

theorem admits44464411 (h : Branch ⟨4,4,4,6⟩ ⟨4,4,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok44464411_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok44464411_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok44464411_2 (members h).2.1 p2 h)

theorem admits44465311 (h : Branch ⟨4,4,4,6⟩ ⟨5,3,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨4,4,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4|p5
  · exact False.elim (exclude ok44465311_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok44465311_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok44465311_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok44465311_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok44465311_4 (members h).2.1 p4 h)
  · exact False.elim (exclude ok44465311_5 (members h).2.1 p5 h)

theorem initial4446 (h : Branch ⟨4,4,4,6⟩ u v x) : False := by
  have m := cases4446 (forget h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact admits44463511 h
  · exact admits44464411 h
  · exact admits44465311 h

end NDCSGeneral.Q3.After
