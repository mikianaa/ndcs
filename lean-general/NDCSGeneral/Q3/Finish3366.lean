import NDCSGeneral.Q3.Reduce3366
import NDCSGeneral.Q3.Filter00
import NDCSGeneral.Q3.Filter10
import NDCSGeneral.Q3.Filter20

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}
def final3366 (u : Vec) : List Vec :=
  if u = ⟨1,1,3,5⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨1,1,5,3⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩] else
  if u = ⟨3,4,1,2⟩ then [⟨1,1,3,5⟩] else
  if u = ⟨3,4,2,1⟩ then [⟨1,1,5,3⟩] else
  if u = ⟨3,5,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨4,3,1,2⟩ then [⟨1,1,3,5⟩] else
  if u = ⟨4,3,2,1⟩ then [⟨1,1,5,3⟩] else
  if u = ⟨4,4,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  if u = ⟨5,3,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] else
  []

theorem finish3366 (h : Branch ⟨3,3,6,6⟩ u v x) : x ∈ final3366 u := by
  have m := (members h).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have l := admits33661135 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits336611354411 h)
    · decide +kernel
  · have l := admits33661144 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact False.elim (admits336611441135 h)
    · exact False.elim (admits336611441135 (rotate (σ := swap0132) (by simp [rotations]) h))
  · have l := admits33661153 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact False.elim (admits336611354411 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
  · have l := admits33661234 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl
    · exact False.elim (admits336612341135 h)
  · have l := admits33661243 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl
    · exact False.elim (admits336612341135 (rotate (σ := swap0132) (by simp [rotations]) h))
  · exact False.elim (admits33661333 h)
  · have l := admits33662134 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl
    · exact False.elim (admits336612341135 (rotate (σ := swap1023) (by simp [rotations]) h))
  · have l := admits33662143 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl
    · exact False.elim (admits336612341135 (rotate (σ := swap1032) (by simp [rotations]) h))
  · exact False.elim (admits33662224 h)
  · exact False.elim (admits33662233 h)
  · exact False.elim (admits33662242 h)
  · exact False.elim (admits33662323 h)
  · exact False.elim (admits33662332 h)
  · have l := admits33662422 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact False.elim (admits336624221135 h)
    · exact False.elim (admits336624221135 (rotate (σ := swap0132) (by simp [rotations]) h))
  · exact False.elim (admits33663133 h)
  · exact False.elim (admits33663223 h)
  · exact False.elim (admits33663232 h)
  · exact False.elim (admits33663313 h)
  · exact False.elim (admits33663322 h)
  · exact False.elim (admits33663331 h)
  · have l := admits33663412 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · decide +kernel
    · exact False.elim (admits336634121153 h)
  · have l := admits33663421 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact False.elim (admits336634121153 (rotate (σ := swap0132) (by simp [rotations]) h))
    · decide +kernel
  · have l := admits33663511 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits336635111144 h)
    · decide +kernel
  · have l := admits33664222 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact False.elim (admits336624221135 (rotate (σ := swap1023) (by simp [rotations]) h))
    · exact False.elim (admits336624221135 (rotate (σ := swap1032) (by simp [rotations]) h))
  · have l := admits33664312 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · decide +kernel
    · exact False.elim (admits336634121153 (rotate (σ := swap1023) (by simp [rotations]) h))
  · have l := admits33664321 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact False.elim (admits336634121153 (rotate (σ := swap1032) (by simp [rotations]) h))
    · decide +kernel
  · exact admits33664411 h
  · have l := admits33665311 h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl|rfl
    · decide +kernel
    · exact False.elim (admits336635111144 (rotate (σ := swap1023) (by simp [rotations]) h))
    · decide +kernel

end NDCSGeneral.Q3.After
