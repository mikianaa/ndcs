import NDCSGeneral.Q3.AfterMissing
import NDCSGeneral.Q3.Finish2466
import NDCSGeneral.Q3.Finish3366
import NDCSGeneral.Q3.Filter01
import NDCSGeneral.Q3.Filter02
import NDCSGeneral.Q3.Filter11
import NDCSGeneral.Q3.Filter12
import NDCSGeneral.Q3.Filter21
import NDCSGeneral.Q3.Filter22

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
variable {r u v x : Vec}

def Empty77 (r u x : Vec) :=
  Loose r u zeroW x ∧ ∀ v ∈ incidences, Branch r u v x

theorem zero_rotate {σ : Vec → Vec} (m : σ ∈ rotations) : σ zeroW = zeroW := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem empty_rotate {σ : Vec → Vec} (m : σ ∈ rotations) (h : Empty77 r u x) :
    Empty77 (σ r) (σ u) (σ x) := by
  constructor
  · have k := loose_rotate m h.1
    rw [zero_rotate m] at k
    exact k
  intro y hy
  have a : Relax (σ zeroW) y := by rw [zero_rotate m]; simp [zeroW,Relax]
  obtain ⟨z,rfl,_⟩ := relax_rotate m a
  exact rotate m (h.2 _ (inc_back m hy))

theorem empty_of_zero {s : Family} {b : Int} {P : Board} {F G : Choice} {N : Nat}
    (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (pad : Padded s b P F G)
    (no : raw s b P 77 = zeroW) :
    Empty77 (actual s b P) (allocate F G 11) (allocate F G 13) := by
  let patch := fun J : Choice => fun n => if n = 77 then zeroW else J n
  have dom (j : Nat) : below (raw s b P j) (allocate F G j) :=
    fun e he => Nat.le_trans (Nat.le_add_right ..) (raw_padded empty pad j e he)
  have z (e : Coord) (he : e ∈ coords) : e zeroW = 0 := by
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> rfl
  have eq (n) : allocate (patch F) (patch G) n = if n = 77 then zeroW else allocate F G n := by
    by_cases a : n = 77 <;> simp [allocate,patch,a,mid_self]
  constructor
  · refine ⟨patch F,patch G,N,fun n _ l => by simpa [patch,l] using hf n,
      fun n _ l => by simpa [patch,l] using hg n,rfl,by rw [eq]; rfl,rfl,
      all_small cov cl hb h lim live empty ?_ ?_⟩
    · intro n e m
      rw [eq]; split
      · rw [z e m]; decide
      exact (tiny e m (hf n) (hg n)).2
    intro n
    rw [eq]; split
    · next a => subst n; rw [no]; exact fun e _ => Nat.le_refl _
    exact dom n
  intro y hy
  apply complete cov cl hb h lim live empty hf hg pad
    _ (incidences_ok _ (hf 11) _ (hg 11)) (dom 11) _ hy _ _
    (incidences_ok _ (hf 13) _ (hg 13)) (dom 13)
  rw [no]
  intro e he; rw [z e he]; exact Nat.zero_le _

def zeroCases : List (Vec × Vec) := [(⟨1,1,3,5⟩,⟨1,1,3,5⟩), (⟨1,1,3,5⟩,⟨1,1,4,4⟩), (⟨1,1,3,5⟩,⟨1,1,5,3⟩), (⟨1,1,3,5⟩,⟨1,2,3,4⟩), (⟨1,1,3,5⟩,⟨1,2,4,3⟩), (⟨1,1,3,5⟩,⟨2,1,3,4⟩), (⟨1,1,3,5⟩,⟨2,1,4,3⟩), (⟨1,1,3,5⟩,⟨3,4,1,2⟩), (⟨1,1,3,5⟩,⟨3,5,1,1⟩), (⟨1,1,3,5⟩,⟨4,4,1,1⟩), (⟨1,1,3,5⟩,⟨5,3,1,1⟩), (⟨1,1,4,4⟩,⟨1,1,3,5⟩), (⟨1,1,4,4⟩,⟨3,5,1,1⟩), (⟨1,2,3,4⟩,⟨1,1,3,5⟩), (⟨3,5,1,1⟩,⟨1,1,3,5⟩)]

theorem zeroCases3366 (h : Empty77 ⟨3,3,6,6⟩ u x) :
    False := by
  have b := h.2 ⟨1,1,3,5⟩ (by decide +kernel)
  have e := finish3366 b
  have a := (members b).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    · have l := admits336611351135 (h.2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611351144 (h.2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611351153 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611353511 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611353511 ((empty_rotate (σ := swap1023) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · exact False.elim (List.not_mem_nil e)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩, ⟨5,3,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl
    · have l := admits336611351153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611351144 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611351135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611353511 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336611353511 ((empty_rotate (σ := swap1032) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · exact False.elim (List.not_mem_nil e)
  · change x ∈ [⟨1,1,3,5⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl
    · have l := admits336634121135 (h.2 ⟨5,3,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨5,3,1,1⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩]) l)
  · change x ∈ [⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl
    · have l := admits336634121135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨5,3,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨5,3,1,1⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits336635111135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336635111135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · exact False.elim (List.not_mem_nil e)
  · change x ∈ [⟨1,1,3,5⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl
    · have l := admits336634121135 ((empty_rotate (σ := swap1023) (by simp [rotations]) h).2 ⟨5,3,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨5,3,1,1⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩]) l)
  · change x ∈ [⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl
    · have l := admits336634121135 ((empty_rotate (σ := swap1032) (by simp [rotations]) h).2 ⟨5,3,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨5,3,1,1⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits336644111135 (h.2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336644111135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits336635111135 ((empty_rotate (σ := swap1023) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits336635111135 ((empty_rotate (σ := swap1032) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)

theorem zeroCases2466 (h : Empty77 ⟨2,4,6,6⟩ u x) :
    (u,x) ∈ zeroCases ∨ (swap0132 u,swap0132 x) ∈ zeroCases := by
  have b := h.2 ⟨1,1,3,5⟩ (by decide +kernel)
  have e := finish2466 b
  have a := (members b).1
  simp only [incidences,List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have l := admits246611351333 (h.2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
    · have l := admits246611352224 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352233 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352242 (h.2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352323 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352332 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352422 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353133 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353223 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353232 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353313 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353322 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353331 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · have l := admits246611353421 (h.2 ⟨1,1,5,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,5,3⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · have l := admits246611354222 (h.2 ⟨4,2,2,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨4,2,2,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611354312 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611354321 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · decide +kernel
    · have l := admits246611441144 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have l := admits246611351333 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
    · have l := admits246611352242 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352233 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352224 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352332 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352323 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611352422 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353133 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353232 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353223 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353331 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353322 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353313 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611353421 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,5,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,5,3⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
    · have l := admits246611354222 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨4,2,2,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨4,2,2,2⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611354321 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246611354312 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · decide +kernel
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · decide +kernel
    · have l := admits246612341144 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246612341153 (h.2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246612343511 (h.2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · have l := admits246612341153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246612341144 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · have l := admits246612343511 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246613331135 (h.2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246613331135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,4,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,4,4⟩ : Vec) ∉ [⟨1,1,3,5⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · have l := admits246621341135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246621341144 (h.2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨5,3,1,1⟩]) l)
    · have l := admits246621341153 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246621343511 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · have l := admits246621341153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246621341144 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨5,3,1,1⟩]) l)
    · have l := admits246621341135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246621343511 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · have l := admits246622241135 (h.2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622241144 (h.2 ⟨3,4,1,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,4,1,2⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622241153 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622243511 (h.2 ⟨2,3,2,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,3,2,3⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246622331135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622331135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨3,5,1,1⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl
    · have l := admits246622241153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622241144 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,4,1,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,4,1,2⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622241135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,4,2⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,4,2⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246622243511 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,3,2,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,3,2,3⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246623231135 (h.2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246623231153 (h.2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246623231153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246623231135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · have l := admits246624221135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246624221144 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246624221135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,1,3,3⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246631331135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246631331135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246632231135 (h.2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246632231153 (h.2 ⟨3,5,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,5,1,1⟩ : Vec) ∉ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246632231153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,5,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,5,1,1⟩ : Vec) ∉ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246632231135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246633131135 (h.2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246633131153 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246633221135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246633221135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246633131153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246633131135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,3,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,3,1⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,3,2,3⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · have l := admits246634121135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246634121144 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246634121153 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · have l := admits246634121153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246634121144 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,4,1,2⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246634121135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩, ⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨1,3,3,3⟩, ⟨2,1,3,4⟩, ⟨2,1,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,4,2⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide +kernel
    · have l := admits246635111144 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,2,3,4⟩, ⟨1,2,4,3⟩, ⟨2,2,2,4⟩, ⟨2,2,3,3⟩, ⟨2,2,4,2⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · decide +kernel
    · have l := admits246635111234 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635111234 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635111333 (h.2 ⟨3,5,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,5,1,1⟩ : Vec) ∉ [⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635112134 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635112134 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635112224 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246635112224 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246642221135 (h.2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246642221135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨3,3,1,3⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,3,1,3⟩ : Vec) ∉ [⟨3,5,1,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246643121135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246643121153 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246643121153 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246643121135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,4,4⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · have l := admits246644111135 (h.2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246644111144 (h.2 ⟨3,5,1,1⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨3,5,1,1⟩ : Vec) ∉ [⟨5,3,1,1⟩]) l)
    · have l := admits246644111135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨1,1,3,5⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨1,1,3,5⟩ : Vec) ∉ [⟨1,3,3,3⟩, ⟨2,3,2,3⟩, ⟨2,3,3,2⟩, ⟨2,4,2,2⟩, ⟨3,2,2,3⟩, ⟨3,2,3,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
  · change x ∈ [⟨1,1,3,5⟩, ⟨1,1,5,3⟩] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · have l := admits246653111135 (h.2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)
    · have l := admits246653111135 ((empty_rotate (σ := swap0132) (by simp [rotations]) h).2 ⟨2,2,2,4⟩ (by decide +kernel))
      exact False.elim ((by decide +kernel : (⟨2,2,2,4⟩ : Vec) ∉ [⟨2,4,2,2⟩, ⟨3,3,1,3⟩, ⟨3,3,2,2⟩, ⟨3,3,3,1⟩, ⟨3,4,1,2⟩, ⟨3,4,2,1⟩, ⟨3,5,1,1⟩, ⟨4,2,2,2⟩, ⟨4,3,1,2⟩, ⟨4,3,2,1⟩, ⟨4,4,1,1⟩, ⟨5,3,1,1⟩]) l)

end NDCSGeneral.Q3.After
