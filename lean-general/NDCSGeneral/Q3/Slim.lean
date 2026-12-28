import NDCSGeneral.Q3.DeepRotate

namespace NDCSGeneral.Q3.Dense
open Grid Twenty Pure After
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def slim : List Vec := [⟨1,1,3,4⟩, ⟨1,1,4,3⟩, ⟨1,2,2,4⟩, ⟨1,2,3,3⟩, ⟨1,2,4,2⟩, ⟨1,3,2,3⟩, ⟨1,3,3,2⟩, ⟨1,4,2,2⟩, ⟨2,1,2,4⟩, ⟨2,1,3,3⟩, ⟨2,1,4,2⟩, ⟨2,2,1,4⟩, ⟨2,2,2,3⟩, ⟨2,2,3,2⟩, ⟨2,2,4,1⟩, ⟨2,3,1,3⟩, ⟨2,3,2,2⟩, ⟨2,3,3,1⟩, ⟨2,4,1,2⟩, ⟨2,4,2,1⟩, ⟨3,1,2,3⟩, ⟨3,1,3,2⟩, ⟨3,2,1,3⟩, ⟨3,2,2,2⟩, ⟨3,2,3,1⟩, ⟨3,3,1,2⟩, ⟨3,3,2,1⟩, ⟨3,4,1,1⟩, ⟨4,1,2,2⟩, ⟨4,2,1,2⟩, ⟨4,2,2,1⟩, ⟨4,3,1,1⟩]

def le (u v : Vec) := u.a ≤ v.a ∧ u.b ≤ v.b ∧ u.c ≤ v.c ∧ u.d ≤ v.d
instance (u v : Vec) : Decidable (le u v) := by unfold le; infer_instance

def core11 : List Vec := [⟨1,1,3,5⟩,⟨1,1,5,3⟩,⟨3,5,1,1⟩]
def core13 : List Vec := ⟨1,1,4,4⟩ :: core11

theorem loose2466_11 : ∀ d ∈ slim, ∀ x ∈ incidences,
    (∀ u ∈ incidences, le d u → x ∈ final2466 u) → x ∈ core13 := by decide +kernel

theorem loose2466_13 : ∀ d ∈ slim, ∀ x ∈ incidences,
    (∀ u ∈ incidences, le d u → u ∈ final2466 x) → x ∈ core11 := by decide +kernel

theorem loose3366_11 : ∀ d ∈ slim, ∀ x ∈ incidences,
    (∀ u ∈ incidences, le d u → x ∈ final3366 u) → False := by decide +kernel

theorem loose3366_13 : ∀ d ∈ slim, ∀ x ∈ incidences,
    (∀ u ∈ incidences, le d u → u ∈ final3366 x) → False := by decide +kernel

theorem more_choices : ∀ d ∈ slim, ∃ u ∈ incidences, le d u ∧ u ∉ core13 ∧ u ∉ core11 :=
  by decide +kernel

theorem drop_a : ∀ x ∈ incidences, (x.b=5 → x.a=3) ∧
    (2 ≤ x.a → x.b ≠ 5 → Vec.mk (x.a-1) x.b x.c x.d ∈ slim) :=
  by decide +kernel

theorem drop_b : ∀ x ∈ incidences, (x.a=5 → x.b=3) ∧
    (2 ≤ x.b → x.a ≠ 5 → Vec.mk x.a (x.b-1) x.c x.d ∈ slim) :=
  by decide +kernel

theorem drop_c : ∀ x ∈ incidences, (x.d=5 → x.c=3) ∧
    (2 ≤ x.c → x.d ≠ 5 → Vec.mk x.a x.b (x.c-1) x.d ∈ slim) :=
  by decide +kernel

theorem drop_d : ∀ x ∈ incidences, (x.c=5 → x.d=3) ∧
    (2 ≤ x.d → x.c ≠ 5 → Vec.mk x.a x.b x.c (x.d-1) ∈ slim) :=
  by decide +kernel

def Geometry (v : Vec) :=
  1 ≤ v.a ∧ 1 ≤ v.b ∧ 1 ≤ v.c ∧ 1 ≤ v.d ∧
  (v.a=5 → 3 ≤ v.b) ∧ (v.b=5 → 3 ≤ v.a) ∧ (v.c=5 → 3 ≤ v.d) ∧ (v.d=5 → 3 ≤ v.c)

theorem deficient {a x : Vec} (g : Geometry a) (m : x ∈ incidences) (h : le a x)
    (n : a ≠ x) : ∃ d ∈ slim, le a d := by
  unfold Geometry at g
  unfold le at h
  have ne : a.a < x.a ∨ a.b < x.b ∨ a.c < x.c ∨ a.d < x.d := by
    cases a; cases x; simp only [ne_eq,Vec.mk.injEq] at n; dsimp at h ⊢; omega
  have sub_a (l : a.a < x.a) (t : x.b ≠ 5) : ∃ d ∈ slim, le a d :=
    ⟨_,(drop_a x m).2 (by omega) t,by unfold le; dsimp; omega⟩
  have sub_b (l : a.b < x.b) (t : x.a ≠ 5) : ∃ d ∈ slim, le a d :=
    ⟨_,(drop_b x m).2 (by omega) t,by unfold le; dsimp; omega⟩
  have sub_c (l : a.c < x.c) (t : x.d ≠ 5) : ∃ d ∈ slim, le a d :=
    ⟨_,(drop_c x m).2 (by omega) t,by unfold le; dsimp; omega⟩
  have sub_d (l : a.d < x.d) (t : x.c ≠ 5) : ∃ d ∈ slim, le a d :=
    ⟨_,(drop_d x m).2 (by omega) t,by unfold le; dsimp; omega⟩
  apply Classical.byContradiction
  intro bad
  have ha := (drop_a x m).1
  have na : ¬(a.a < x.a ∧ x.b ≠ 5) := fun k => bad (sub_a k.1 k.2)
  have hb := (drop_b x m).1
  have nb : ¬(a.b < x.b ∧ x.a ≠ 5) := fun k => bad (sub_b k.1 k.2)
  have hc := (drop_c x m).1
  have nc : ¬(a.c < x.c ∧ x.d ≠ 5) := fun k => bad (sub_c k.1 k.2)
  have hd := (drop_d x m).1
  have nd : ¬(a.d < x.d ∧ x.c ≠ 5) := fun k => bad (sub_d k.1 k.2)
  omega

end NDCSGeneral.Q3.Dense
