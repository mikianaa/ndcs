import NDCSGeneral.Q3.AfterMissing
import NDCSGeneral.Q3.Finish3366
import NDCSGeneral.Q3.Reduce2466

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

def down11 : List (Vec × Vec) := [(⟨0,0,2,4⟩,⟨1,1,3,5⟩), (⟨0,0,2,4⟩,⟨1,1,4,4⟩), (⟨0,0,2,4⟩,⟨1,1,5,3⟩), (⟨0,0,2,4⟩,⟨3,5,1,1⟩), (⟨0,0,3,3⟩,⟨1,1,3,5⟩), (⟨0,1,2,3⟩,⟨1,1,3,5⟩), (⟨0,1,2,3⟩,⟨1,1,5,3⟩), (⟨0,2,2,2⟩,⟨1,1,3,5⟩), (⟨1,0,2,3⟩,⟨1,1,3,5⟩), (⟨1,0,2,3⟩,⟨1,1,5,3⟩), (⟨1,1,1,3⟩,⟨1,1,3,5⟩), (⟨1,1,1,3⟩,⟨1,1,5,3⟩), (⟨1,1,2,2⟩,⟨1,1,3,5⟩), (⟨1,2,1,2⟩,⟨1,1,3,5⟩), (⟨1,2,1,2⟩,⟨1,1,5,3⟩), (⟨1,3,1,1⟩,⟨1,1,3,5⟩), (⟨2,0,2,2⟩,⟨1,1,3,5⟩), (⟨2,1,1,2⟩,⟨1,1,3,5⟩), (⟨2,1,1,2⟩,⟨1,1,5,3⟩), (⟨2,2,0,2⟩,⟨1,1,3,5⟩), (⟨2,2,0,2⟩,⟨1,1,5,3⟩), (⟨2,2,1,1⟩,⟨1,1,3,5⟩), (⟨2,3,0,1⟩,⟨1,1,3,5⟩), (⟨2,3,0,1⟩,⟨1,1,5,3⟩), (⟨2,4,0,0⟩,⟨1,1,3,5⟩), (⟨2,4,0,0⟩,⟨1,1,4,4⟩), (⟨3,1,1,1⟩,⟨1,1,3,5⟩), (⟨3,2,0,1⟩,⟨1,1,3,5⟩), (⟨3,2,0,1⟩,⟨1,1,5,3⟩), (⟨3,3,0,0⟩,⟨1,1,3,5⟩), (⟨4,2,0,0⟩,⟨1,1,3,5⟩)]

theorem routes2466_11 (h : Missing11 ⟨2,4,6,6⟩ u v x) : (drop1 u,x) ∈ down11 ∨ (drop1 (swap0132 u),swap0132 x) ∈ down11 := by
  have e : ∀ u ∈ incidences, ∀ x ∈ at2466 u,
      (∃ y ∈ incidences, Relax u y ∧ x ∉ at2466 y) ∨ (drop1 u,x) ∈ down11 ∨ (drop1 (swap0132 u),swap0132 x) ∈ down11 := by decide +kernel
  rcases e u (members h.1).1 x (initial2466 h.1) with ⟨y,hy,rel,bad⟩|l
  · exact False.elim (bad (initial2466 (h.2.2 y hy rel)))
  exact l

theorem routes3366_11 (h : Missing11 ⟨3,3,6,6⟩ u v x) : False := by
  have e : ∀ u ∈ incidences, ∀ x ∈ final3366 u,
      (∃ y ∈ incidences, Relax u y ∧ x ∉ final3366 y) ∨ False := by decide +kernel
  rcases e u (members h.1).1 x (finish3366 h.1) with ⟨y,hy,rel,bad⟩|l
  · exact False.elim (bad (finish3366 (h.2.2 y hy rel)))
  exact l

def down13 : List (Vec × Vec) := [(⟨1,1,3,5⟩,⟨0,0,2,4⟩), (⟨1,1,3,5⟩,⟨0,0,3,3⟩), (⟨1,1,3,5⟩,⟨0,0,4,2⟩), (⟨1,1,3,5⟩,⟨0,1,2,3⟩), (⟨1,1,3,5⟩,⟨0,1,3,2⟩), (⟨1,1,3,5⟩,⟨0,2,2,2⟩), (⟨1,1,3,5⟩,⟨1,0,2,3⟩), (⟨1,1,3,5⟩,⟨1,0,3,2⟩), (⟨1,1,3,5⟩,⟨1,1,1,3⟩), (⟨1,1,3,5⟩,⟨1,1,2,2⟩), (⟨1,1,3,5⟩,⟨1,1,3,1⟩), (⟨1,1,3,5⟩,⟨1,2,1,2⟩), (⟨1,1,3,5⟩,⟨1,2,2,1⟩), (⟨1,1,3,5⟩,⟨1,3,1,1⟩), (⟨1,1,3,5⟩,⟨2,0,2,2⟩), (⟨1,1,3,5⟩,⟨2,1,1,2⟩), (⟨1,1,3,5⟩,⟨2,1,2,1⟩), (⟨1,1,3,5⟩,⟨2,2,0,2⟩), (⟨1,1,3,5⟩,⟨2,2,1,1⟩), (⟨1,1,3,5⟩,⟨2,2,2,0⟩), (⟨1,1,3,5⟩,⟨2,3,0,1⟩), (⟨1,1,3,5⟩,⟨2,3,1,0⟩), (⟨1,1,3,5⟩,⟨2,4,0,0⟩), (⟨1,1,3,5⟩,⟨3,1,1,1⟩), (⟨1,1,3,5⟩,⟨3,2,0,1⟩), (⟨1,1,3,5⟩,⟨3,2,1,0⟩), (⟨1,1,3,5⟩,⟨3,3,0,0⟩), (⟨1,1,3,5⟩,⟨4,2,0,0⟩), (⟨3,5,1,1⟩,⟨0,0,2,4⟩)]

theorem routes2466_13 (h : Missing13 ⟨2,4,6,6⟩ u v x) : (u,drop1 x) ∈ down13 ∨ (swap0132 u,drop1 (swap0132 x)) ∈ down13 := by
  have e : ∀ u ∈ incidences, ∀ x ∈ at2466 u,
      (∃ y ∈ incidences, Relax x y ∧ y ∉ at2466 u) ∨ (u,drop1 x) ∈ down13 ∨ (swap0132 u,drop1 (swap0132 x)) ∈ down13 := by decide +kernel
  rcases e u (members h.1).1 x (initial2466 h.1) with ⟨y,hy,rel,bad⟩|l
  · exact False.elim (bad (initial2466 (h.2.2 y hy rel)))
  exact l

theorem routes3366_13 (h : Missing13 ⟨3,3,6,6⟩ u v x) : False := by
  have e : ∀ u ∈ incidences, ∀ x ∈ final3366 u,
      (∃ y ∈ incidences, Relax x y ∧ y ∉ final3366 u) ∨ False := by decide +kernel
  rcases e u (members h.1).1 x (finish3366 h.1) with ⟨y,hy,rel,bad⟩|l
  · exact False.elim (bad (finish3366 (h.2.2 y hy rel)))
  exact l

end NDCSGeneral.Q3.After
