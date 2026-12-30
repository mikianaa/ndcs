import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.ExtraV336612341135
import NDCSGeneral.Q3.ExtraV336635111144
import NDCSGeneral.Q3.ExtraV336644111135
import NDCSGeneral.Q3.ExtraV336611351135
import NDCSGeneral.Q3.ExtraV246611441234
import NDCSGeneral.Q3.ExtraV246612342134
import NDCSGeneral.Q3.ExtraV246624221234
import NDCSGeneral.Q3.ExtraV246634121234
import NDCSGeneral.Q3.ExtraV246632231153

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits336612341135 (h : Branch ⟨3,3,6,6⟩ ⟨1,2,3,4⟩ v ⟨1,1,3,5⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,4,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok336612341135_0 p0 (by simp) h)
  · exact False.elim (exclude ok336612341135_1 p1 (by simp) h)

theorem admits336635111144 (h : Branch ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,4,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩] ∨ z ∈ [⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok336635111144_0 p0 (by simp) h)
  · exact False.elim (exclude ok336635111144_1 p1 (by simp) h)

theorem admits336644111135 (h : Branch ⟨3,3,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,3,5⟩) : v ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact p0
  · exact False.elim (exclude ok336644111135_0 p1 (by simp) h)
  · exact False.elim (exclude ok336644111135_1 p2 (by simp) h)

theorem admits336611351135 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,3,5⟩) : v ∈ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨3,2,2,3⟩] ∨ z ∈ [⟨3,3,3,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,3,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok336611351135_0 p1 (by simp) h)
  · exact False.elim (exclude ok336611351135_1 p2 (by simp) h)
  · exact False.elim (exclude ok336611351135_2 p3 (by simp) h)

theorem admits246611441234 (h : Branch ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ v ⟨1,2,3,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246611441234_0 p0 (by simp) h)
  · exact False.elim (exclude ok246611441234_1 p1 (by simp) h)

theorem admits246612342134 (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨2,1,3,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨3,1,3,3⟩] ∨ z ∈ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246612342134_0 p0 (by simp) h)
  · exact False.elim (exclude ok246612342134_1 p1 (by simp) h)

theorem admits246624221234 (h : Branch ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ v ⟨1,2,3,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246624221234_0 p0 (by simp) h)
  · exact False.elim (exclude ok246624221234_1 p1 (by simp) h)

theorem admits246634121234 (h : Branch ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,2,3,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246634121234_0 p0 (by simp) h)
  · exact False.elim (exclude ok246634121234_1 p1 (by simp) h)

theorem admits246632231153 (h : Branch ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ v ⟨1,1,5,3⟩) : v ∈ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok246632231153_0 p1 (by simp) h)
  · exact False.elim (exclude ok246632231153_1 p2 (by simp) h)
  · exact False.elim (exclude ok246632231153_2 p3 (by simp) h)

def filter20 (r u x : Vec) : List Vec :=
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,2,3,4⟩ ∧ x = ⟨1,1,3,5⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨3,5,1,1⟩ ∧ x = ⟨1,1,4,4⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨4,4,1,1⟩ ∧ x = ⟨1,1,3,5⟩ then [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,3,5⟩ ∧ x = ⟨1,1,3,5⟩ then [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨1,1,4,4⟩ ∧ x = ⟨1,2,3,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨1,2,3,4⟩ ∧ x = ⟨2,1,3,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨2,4,2,2⟩ ∧ x = ⟨1,2,3,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨3,4,1,2⟩ ∧ x = ⟨1,2,3,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨3,2,2,3⟩ ∧ x = ⟨1,1,5,3⟩ then [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  incidences

theorem guard20 (h : Branch r u v x) : v ∈ filter20 r u x := by
  unfold filter20
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336612341135 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336635111144 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336644111135 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336611351135 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246611441234 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246612342134 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246624221234 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246634121234 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits246632231153 h
  exact (members h).2.1

end NDCSGeneral.Q3.After
