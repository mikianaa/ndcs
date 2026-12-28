import NDCSGeneral.Q3.AfterPerm
import NDCSGeneral.Q3.ExtraV336611354411
import NDCSGeneral.Q3.ExtraV336624221135
import NDCSGeneral.Q3.ExtraV336611351144
import NDCSGeneral.Q3.ExtraV336635111135
import NDCSGeneral.Q3.ExtraV246611444411
import NDCSGeneral.Q3.ExtraV246613331144
import NDCSGeneral.Q3.ExtraV246621341144
import NDCSGeneral.Q3.ExtraV246635111333
import NDCSGeneral.Q3.ExtraV246642221135

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

theorem admits336611354411 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨4,4,1,1⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok336611354411_0 p0 (by simp) h)
  · exact False.elim (exclude ok336611354411_1 p1 (by simp) h)

theorem admits336624221135 (h : Branch ⟨3,3,6,6⟩ ⟨2,4,2,2⟩ v ⟨1,1,3,5⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact False.elim (exclude ok336624221135_0 p0 (by simp) h)
  · exact False.elim (exclude ok336624221135_1 p1 (by simp) h)
  · exact False.elim (exclude ok336624221135_2 p2 (by simp) h)

theorem admits336611351144 (h : Branch ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ v ⟨1,1,4,4⟩) : v ∈ [⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact p0
  · exact False.elim (exclude ok336611351144_0 p1 (by simp) h)
  · exact False.elim (exclude ok336611351144_1 p2 (by simp) h)

theorem admits336635111135 (h : Branch ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,1,3,5⟩) : v ∈ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩] ∨ z ∈ [⟨4,2,2,2⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok336635111135_0 p1 (by simp) h)
  · exact False.elim (exclude ok336635111135_1 p2 (by simp) h)
  · exact False.elim (exclude ok336635111135_2 p3 (by simp) h)

theorem admits246611444411 (h : Branch ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ v ⟨4,4,1,1⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩] ∨ z ∈ [⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1
  · exact False.elim (exclude ok246611444411_0 p0 (by simp) h)
  · exact False.elim (exclude ok246611444411_1 p1 (by simp) h)

theorem admits246613331144 (h : Branch ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ v ⟨1,1,4,4⟩) : False := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨2,4,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact False.elim (exclude ok246613331144_0 p0 (by simp) h)
  · exact False.elim (exclude ok246613331144_1 p1 (by simp) h)
  · exact False.elim (exclude ok246613331144_2 p2 (by simp) h)
  · exact False.elim (exclude ok246613331144_3 p3 (by simp) h)

theorem admits246621341144 (h : Branch ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ v ⟨1,1,4,4⟩) : v ∈ [⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨5,3,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2
  · exact p0
  · exact False.elim (exclude ok246621341144_0 p1 (by simp) h)
  · exact False.elim (exclude ok246621341144_1 p2 (by simp) h)

theorem admits246635111333 (h : Branch ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ v ⟨1,3,3,3⟩) : v ∈ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,5,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok246635111333_0 p1 (by simp) h)
  · exact False.elim (exclude ok246635111333_1 p2 (by simp) h)
  · exact False.elim (exclude ok246635111333_2 p3 (by simp) h)

theorem admits246642221135 (h : Branch ⟨2,4,6,6⟩ ⟨4,2,2,2⟩ v ⟨1,1,3,5⟩) : v ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] := by
  have cx := (members h).2.1
  have e : ∀ z ∈ incidences, z ∈ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] ∨ z ∈ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨4,3,1,2⟩] ∨ z ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨4,2,2,2⟩] ∨ z ∈ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,2,1⟩, ⟨4,3,2,1⟩] := by decide +kernel
  rcases e _ cx with p0|p1|p2|p3
  · exact p0
  · exact False.elim (exclude ok246642221135_0 p1 (by simp) h)
  · exact False.elim (exclude ok246642221135_1 p2 (by simp) h)
  · exact False.elim (exclude ok246642221135_2 p3 (by simp) h)

def filter00 (r u x : Vec) : List Vec :=
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,3,5⟩ ∧ x = ⟨4,4,1,1⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨2,4,2,2⟩ ∧ x = ⟨1,1,3,5⟩ then [] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨1,1,3,5⟩ ∧ x = ⟨1,1,4,4⟩ then [⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨3,3,6,6⟩ ∧ u = ⟨3,5,1,1⟩ ∧ x = ⟨1,1,3,5⟩ then [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨1,1,4,4⟩ ∧ x = ⟨4,4,1,1⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨1,3,3,3⟩ ∧ x = ⟨1,1,4,4⟩ then [] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨2,1,3,4⟩ ∧ x = ⟨1,1,4,4⟩ then [⟨5,3,1,1⟩] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨3,5,1,1⟩ ∧ x = ⟨1,3,3,3⟩ then [⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  if r = ⟨2,4,6,6⟩ ∧ u = ⟨4,2,2,2⟩ ∧ x = ⟨1,1,3,5⟩ then [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] else
  incidences

theorem guard00 (h : Branch r u v x) : v ∈ filter00 r u x := by
  unfold filter00
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336611354411 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits336624221135 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336611351144 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits336635111135 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246611444411 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact False.elim (admits246613331144 h)
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits246621341144 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits246635111333 h
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; exact admits246642221135 h
  exact (members h).2.1

end NDCSGeneral.Q3.After
