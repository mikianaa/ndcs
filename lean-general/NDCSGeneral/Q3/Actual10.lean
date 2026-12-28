import NDCSGeneral.Q3.ExactCharge
import NDCSGeneral.Q3.Representatives

namespace NDCSGeneral.Q3.Ten
open Grid Twenty Pure After Cells
set_option maxHeartbeats 3500000

variable {s : Family} {b : Int} {r : Vec} {J : Choice}

def Checked (r : Vec) (J : Choice) :=
  Next.Charged r J ∧
  (Eight.Two r → ∃ σ ∈ stabilizers r,
    σ (J 77) ∈ left (σ r) (σ (J 11)) (σ (J 13)) ∧
    Next.Charged (σ r) (fun n => σ (J n)))

def Clear := ∀ {r u v x : Vec}, Branch r u v x → v ∉ blocked r u x

theorem checked (a : Clear) (full : Deep.Full r J) : Checked r J := by
  refine ⟨Next.charged full,?_⟩
  intro t
  have h : Branch r (J 11) (J 77) (J 13) := by
    obtain ⟨F,G,M,hf,hg,rfl,k⟩ := full
    exact ⟨F,G,M,hf,hg,rfl,rfl,rfl,k⟩
  obtain ⟨σ,m,e⟩ := canonical t h (fun _ l => a (rotate l h))
  exact ⟨σ,m,e,Next.charged (Deep.simultaneous (subrot m) full)⟩

def AllChoices (r : Vec) (A : Choice) :=
  ∀ J : Choice, (∀ n, J n ∈ incidences) → (∀ n, below (A n) (J n)) →
    ∀ σ ∈ rotations, Checked (σ r) (fun n => σ (J n))

theorem simultaneous (a : Clear) {P : Board} (cov : Covers s) (cl : Clean s)
    (core : SixCore s b) (ne : s.a 15%3 ≠ s.a 30%3) (live : Valid s b P) :
    AllChoices (actual s b P) (raw s b P) := by
  obtain ⟨N,lim⟩ := s.finite
  have vac := split_empty cl core ne live
  intro J mem dom σ m
  have choice (n : Nat) : ∃ t : Vec × Vec, t.1 ∈ options false ∧ t.2 ∈ options false ∧
      mid t.1 t.2 = J n := by
    obtain ⟨x,hx,y,hy,u⟩ := realize _ (mem n)
    exact ⟨(x,y),hx,hy,u⟩
  let F := fun n => (choice n).choose.1
  let G := fun n => (choice n).choose.2
  have f : Allowed false F := fun n => (choice n).choose_spec.1
  have g : Allowed false G := fun n => (choice n).choose_spec.2.1
  have eq : allocate F G = J := funext fun n => (choice n).choose_spec.2.2
  have orig : Deep.Full (actual s b P) J :=
    ⟨F,G,N,f,g,eq,all_visible cov cl core.2.2.1 core.2.2.2.1 lim live vac f g
      (by rw [eq]; exact dom)⟩
  exact checked a (Deep.simultaneous m orig)

def Frontier (s : Family) (b : Int) :=
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         c%5 ≠ d%5 ∧ Valid s b P ∧ Literal s b P ∧ Pure.Losses s b P ∧ Needed s b P ∧
         (∃ σ ∈ rotations, Eight.Two (σ r)) ∧ A 77 ≠ zeroW ∧ Deep.Extend A ∧ Deep.FitsBoard r A ∧
         (Dense.Saturated s b P 11 ∨ Dense.Saturated s b P 13) ∧
         (∀ σ ∈ rotations, Eight.Two (σ r) →
           Dense.Forced (σ r) (σ (A 11)) (σ (A 13)) ∧
           (σ r = ⟨3,3,6,6⟩ → Dense.Saturated s b P 11 ∧ Dense.Saturated s b P 13)) ∧
         AllChoices r A

theorem frontier (a : Clear) (cov : Covers s) (cl : Clean s) (core : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (h : Dense.Necessary s b) : Frontier s b := by
  obtain ⟨c,d,cd,val,lit,lo,need,t,nn,e,f,sat,force⟩ := h
  exact ⟨c,d,cd,val,lit,lo,need,t,nn,e,f,sat,force,simultaneous a cov cl core ne val⟩

def Pending (r u v x y z t : Vec) :=
  Eight.Two r ∧ u ∈ incidences ∧ v ∈ left r u x ∧ x ∈ incidences ∧
  y ∈ incidences ∧ z ∈ incidences ∧ t ∈ incidences ∧
  ∀ w B, Next.good B → Next.inequality r (Next.six u v x y z t) w B Stream.chart0 10 4977

theorem pending (h : Frontier s b) : ∃ r u v x y z t, Pending r u v x y z t := by
  obtain ⟨c,d,_,_,_,_,_,⟨σ,m,t⟩,_,e,_,_,_,all⟩ := h
  let P := board (s.a 15) (s.a 30) c d d
  let r := actual s b P
  obtain ⟨J,j,l,_⟩ := e [] (raw s b P) (by simp)
  obtain ⟨τ,o,a,k⟩ := (all J j l σ m).2 t
  have two : Eight.Two (τ (σ r)) := by
    change τ ∈ stabilizers (σ r) at o
    change Eight.Two (σ r) at t
    generalize σ r = R at t o ⊢
    rcases t with rfl|rfl
    · change τ ∈ [id,swap0132] at o
      simp only [List.mem_cons,List.not_mem_nil,or_false] at o
      rcases o with rfl|rfl <;> exact Or.inl rfl
    change τ ∈ [id,swap0132,swap1023,swap1032] at o
    simp only [List.mem_cons,List.not_mem_nil,or_false] at o
    rcases o with rfl|rfl|rfl|rfl <;> exact Or.inr rfl
  have h (n : Nat) := Dense.inc_rotate (subrot o) (Dense.inc_rotate m (j n))
  exact ⟨_,_,_,_,_,_,_,two,h 11,a,h 13,h 17,h 19,h 23,fun w B g => (k.2 w B g).1⟩

end NDCSGeneral.Q3.Ten
