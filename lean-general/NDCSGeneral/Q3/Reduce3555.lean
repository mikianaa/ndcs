import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.Batch35551135
import NDCSGeneral.Q3.Batch35551153
import NDCSGeneral.Q3.Batch35553511
import NDCSGeneral.Q3.Batch35555311

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits35551135 (h : Branch ⟨3,5,5,5⟩ ⟨1,1,3,5⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,4,1,2⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,5,3⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok35551135_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok35551135_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok35551135_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok35551135_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok35551135_4 (members h).2.1 p4 h)

theorem admits35551153 (h : Branch ⟨3,5,5,5⟩ ⟨1,1,5,3⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩] ∨ z ∈ [⟨3,4,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3|p4
  · exact False.elim (exclude ok35551153_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok35551153_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok35551153_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok35551153_3 (members h).2.1 p3 h)
  · exact False.elim (exclude ok35551153_4 (members h).2.1 p4 h)

theorem admits35553511 (h : Branch ⟨3,5,5,5⟩ ⟨3,5,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] ∨ z ∈ [⟨4,4,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok35553511_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok35553511_1 (members h).2.1 p1 h)
  · exact False.elim (exclude ok35553511_2 (members h).2.1 p2 h)
  · exact False.elim (exclude ok35553511_3 (members h).2.1 p3 h)

theorem admits35555311 (h : Branch ⟨3,5,5,5⟩ ⟨5,3,1,1⟩ v x) : False := by
  have cx := (members h).2.2
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok35555311_0 (members h).2.1 p0 h)
  · exact False.elim (exclude ok35555311_1 (members h).2.1 p1 h)

theorem initial3555 (h : Branch ⟨3,5,5,5⟩ u v x) : False := by
  have m := cases3555 (forget h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact admits35551135 h
  · exact admits35551153 h
  · exact admits35553511 h
  · exact admits35555311 h

end NDCSGeneral.Q3.After
