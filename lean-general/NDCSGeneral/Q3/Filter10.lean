import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.ExtraV336611441135
import NDCSGeneral.Q3.ExtraV336634121153
import NDCSGeneral.Q3.ExtraV336634121135
import NDCSGeneral.Q3.ExtraV336611351153
import NDCSGeneral.Q3.ExtraV336611353511
import NDCSGeneral.Q3.ExtraV246612341234
import NDCSGeneral.Q3.ExtraV246623231144
import NDCSGeneral.Q3.ExtraV246633131144
import NDCSGeneral.Q3.ExtraV246644111144

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits336611441135 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,4,4⟩ v ⟨1,1,3,5⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok336611441135_0 p0 (by simp) h)
  · exact False.elim (exclude ok336611441135_1 p1 (by simp) h)

theorem admits336634121153 (h : Branch ⟨3,3,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,5,3⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok336634121153_0 p0 (by simp) h)
  · exact False.elim (exclude ok336634121153_1 p1 (by simp) h)

theorem admits336634121135 (h : Branch ⟨3,3,6,6⟩ ⟨3,4,1,2⟩ v ⟨1,1,3,5⟩) : v ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok336634121135_0 p1 (by simp) h)
  · exact False.elim (exclude ok336634121135_1 p2 (by simp) h)
  · exact False.elim (exclude ok336634121135_2 p3 (by simp) h)

theorem admits336611351153 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,5,3⟩) : v ∈ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,3,2⟩, ⟨3,1,3,3⟩, ⟨3,2,3,2⟩, ⟨3,3,3,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact p0
  · exact False.elim (exclude ok336611351153_0 p1 (by simp) h)

theorem admits336611353511 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨3,5,1,1⟩) : v ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,2,4,2⟩, ⟨3,2,3,2⟩] ∨ z ∈ [⟨2,3,3,2⟩, ⟨3,3,3,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact p0
  · exact False.elim (exclude ok336611353511_0 p1 (by simp) h)
  · exact False.elim (exclude ok336611353511_1 p2 (by simp) h)

theorem admits246612341234 (h : Branch ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ v ⟨1,2,3,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246612341234_0 p0 (by simp) h)
  · exact False.elim (exclude ok246612341234_1 p1 (by simp) h)

theorem admits246623231144 (h : Branch ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ v ⟨1,1,4,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246623231144_0 p0 (by simp) h)
  · exact False.elim (exclude ok246623231144_1 p1 (by simp) h)

theorem admits246633131144 (h : Branch ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ v ⟨1,1,4,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246633131144_0 p0 (by simp) h)
  · exact False.elim (exclude ok246633131144_1 p1 (by simp) h)

theorem admits246644111144 (h : Branch ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ v ⟨1,1,4,4⟩) : v ∈ [⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok246644111144_0 p1 (by simp) h)
  · exact False.elim (exclude ok246644111144_1 p2 (by simp) h)
  · exact False.elim (exclude ok246644111144_2 p3 (by simp) h)

def filter10 (r u x : Vec) : List Vec :=
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,4,4⟩ ∧ x = ⟨1,1,3,5⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨3,4,1,2⟩ ∧ x = ⟨1,1,5,3⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨3,4,1,2⟩ ∧ x = ⟨1,1,3,5⟩ then [⟨3,5,1,1⟩, ⟨4,4,1,1⟩] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,3,5⟩ ∧ x = ⟨1,1,5,3⟩ then [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,3,5⟩ ∧ x = ⟨3,5,1,1⟩ then [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨1,2,3,4⟩ ∧ x = ⟨1,2,3,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨2,3,2,3⟩ ∧ x = ⟨1,1,4,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨3,3,1,3⟩ ∧ x = ⟨1,1,4,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨4,4,1,1⟩ ∧ x = ⟨1,1,4,4⟩ then [⟨5,3,1,1⟩] else
  incidences

theorem guard10 (h : Branch r u v x) : v ∈ filter10 r u x := by
  unfold filter10
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336611441135 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336634121153 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336634121135 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336611351153 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336611353511 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246612341234 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246623231144 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246633131144 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits246644111144 h
  exact (members h).2.1

end NDCSGeneral.Q3.After
