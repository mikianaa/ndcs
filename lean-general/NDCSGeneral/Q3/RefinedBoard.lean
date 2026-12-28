import NDCSGeneral.Q3.Clear3366
import NDCSGeneral.Q3.ForceColumn
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open Ten Cells

theorem stationary {r : Vec} {τ : Vec → Vec} (t : Eight.Two r)
    (o : τ ∈ stabilizers r) : τ r = r := by
  rcases t with rfl|rfl
  · change τ ∈ [id,swap0132] at o
    simp only [List.mem_cons,List.not_mem_nil,or_false] at o
    rcases o with rfl|rfl <;> rfl
  change τ ∈ [id,swap0132,swap1023,swap1032] at o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at o
  rcases o with rfl|rfl|rfl|rfl <;> rfl

theorem no3366 {u v x y z t : Vec} : ¬Pending ⟨3,3,6,6⟩ u v x y z t := by
  intro p
  have h := shrink cleared (D := []) settle_nil p
  exact (by decide : ¬(⟨3,3,6,6⟩ : Vec) = ⟨2,4,6,6⟩) h.1

def allSix (r : Vec) (A : Choice) (D : List Claim) :=
  ∀ σ ∈ rotations, Eight.Two (σ r) →
    ∀ J : Choice, (∀ n ∈ [11,77,13,17,19,23], J n ∈ incidences ∧ below (A n) (J n)) →
      ∃ τ ∈ stabilizers (σ r), let f := fun n => τ (σ (J n))
                              Leftover D (f 11) (f 77) (f 13) (f 17) (f 19) (f 23)

theorem all_six {D : List Claim} (ok : Settled ⟨2,4,6,6⟩ D) {r : Vec} {A : Choice}
    (ext : Deep.Extend A) (choices : AllChoices r A) :
    (∀ σ ∈ rotations, Eight.Two (σ r) → σ r = ⟨2,4,6,6⟩) ∧ allSix r A D := by
  have go (σ : Vec → Vec) (m : σ ∈ rotations) (two : Eight.Two (σ r))
      (J : Choice) (j : ∀ n, J n ∈ incidences) (l : ∀ n, below (A n) (J n)) :
      σ r = ⟨2,4,6,6⟩ ∧ ∃ τ ∈ stabilizers (σ r),
        let f := fun n => τ (σ (J n))
        Leftover D (f 11) (f 77) (f 13) (f 17) (f 19) (f 23) := by
    obtain ⟨τ,o,a,k⟩ := (choices J j l σ m).2 two
    have eq := stationary two o
    have h (n : Nat) := Dense.inc_rotate (subrot o) (Dense.inc_rotate m (j n))
    have p : Pending (τ (σ r)) (τ (σ (J 11))) (τ (σ (J 77))) (τ (σ (J 13)))
        (τ (σ (J 17))) (τ (σ (J 19))) (τ (σ (J 23))) :=
      ⟨eq.symm ▸ two,h 11,a,h 13,h 17,h 19,h 23,fun w B g => (k.2 w B g).1⟩
    have z := shrink cleared ok p
    exact ⟨eq.symm.trans z.1,τ,o,z.2⟩
  constructor
  · intro σ m two
    obtain ⟨J,j,l,_⟩ := ext [] A (by simp)
    exact (go σ m two J j l).1
  intro σ m two J dom
  obtain ⟨K,j,l,e⟩ := ext _ J dom
  obtain ⟨τ,o,h⟩ := (go σ m two K j l).2
  refine ⟨τ,o,?_⟩
  dsimp only at h ⊢
  rwa [e 11 (by decide),e 77 (by decide),e 13 (by decide),e 17 (by decide),
    e 19 (by decide),e 23 (by decide)] at h

def TightBoard (s : Family) (b : Int) (D : List Claim) :=
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         Valid s b P ∧ Deep.Extend A ∧ AllChoices r A ∧
         (∃ σ ∈ rotations, σ r = ⟨2,4,6,6⟩) ∧
         (Dense.Saturated s b P 11 ∨ Dense.Saturated s b P 13) ∧
         (∀ σ ∈ rotations, Eight.Two (σ r) →
            σ r = ⟨2,4,6,6⟩ ∧ Narrow (σ (A 11)) (σ (A 13))) ∧ allSix r A D

theorem tighter {s : Family} {b : Int} {D : List Claim} (ok : Settled ⟨2,4,6,6⟩ D)
    (h : Refinement s b) : TightBoard s b D := by
  obtain ⟨c,d,v,e,a,⟨σ,m,t⟩,sat,k⟩ := h
  obtain ⟨f,g⟩ := all_six ok e a
  exact ⟨c,d,v,e,a,⟨σ,m,f σ m t⟩,sat,fun ρ l u =>
    ⟨f ρ l u,(k ρ l).1 (f ρ l u)⟩,g⟩
end NDCSGeneral.Q3.Eleven
