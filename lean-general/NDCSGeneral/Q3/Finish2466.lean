import NDCSGeneral.Q3.Reduce2466
import NDCSGeneral.Q3.Filter00
import NDCSGeneral.Q3.Filter10
import NDCSGeneral.Q3.Filter20

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}
def final2466 (u : Vec) : List Vec :=
  if u = ⟨1,1,3,5⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,1,4,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨1,1,5,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,2,3,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨1,2,4,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨1,3,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,1,3,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,1,4,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,2,2,4⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,2,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,2,4,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] else
  if u = ⟨2,3,2,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,3,3,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨2,4,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,1,3,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,2,2,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,2,3,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,1,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,3,3,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,4,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,4,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨3,5,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] else
  if u = ⟨4,2,2,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,1,2⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,2,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,4,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] else
  if u = ⟨5,3,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  []

theorem finish2466 (h : Branch ⟨2,4,6,6⟩ u v x) : x ∈ final2466 u := by
  have m := (members h).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact admits24661135 h
  · have l := admits24661144 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246611441234 h)
    · exact False.elim (admits246611441234 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
    · exact False.elim (admits246611444411 h)
  · exact admits24661153 h
  · have l := admits24661234 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246612341234 h)
    · exact False.elim (admits246612342134 h)
    · decide +kernel
  · have l := admits24661243 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246612341234 (rotate (σ := swap0132) (by simp [rotations]) h))
    · exact False.elim (admits246612342134 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
  · have l := admits24661333 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits246613331144 h)
    · decide +kernel
  · exact admits24662134 h
  · exact admits24662143 h
  · exact admits24662224 h
  · exact admits24662233 h
  · exact admits24662242 h
  · have l := admits24662323 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits246623231144 h)
    · decide +kernel
  · have l := admits24662332 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits246623231144 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
  · have l := admits24662422 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246624221234 h)
    · exact False.elim (admits246624221234 (rotate (σ := swap0132) (by simp [rotations]) h))
  · exact admits24663133 h
  · exact admits24663223 h
  · exact admits24663232 h
  · have l := admits24663313 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits246633131144 h)
    · decide +kernel
  · exact admits24663322 h
  · have l := admits24663331 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits246633131144 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
  · have l := admits24663412 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246634121234 h)
  · have l := admits24663421 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits246634121234 (rotate (σ := swap0132) (by simp [rotations]) h))
  · exact admits24663511 h
  · exact admits24664222 h
  · exact admits24664312 h
  · exact admits24664321 h
  · exact admits24664411 h
  · exact admits24665311 h

end NDCSGeneral.Q3.After
