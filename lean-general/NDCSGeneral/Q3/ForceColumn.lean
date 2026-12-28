import NDCSGeneral.Q3.ForceComposite

namespace NDCSGeneral.Q3.Ten
open Grid Twenty Pure After Cells Dense
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def room (u x : Vec) :=
  !(left ⟨2,4,6,6⟩ u x).isEmpty || !(left ⟨2,4,6,6⟩ (swap0132 u) (swap0132 x)).isEmpty

theorem scarce : ∀ d ∈ slim, ∀ x ∈ core13,
    (∀ u ∈ incidences, Dense.le d u → room u x = true) →
    x = ⟨1,1,3,5⟩ ∨ x = ⟨1,1,5,3⟩ := by decide +kernel

theorem thin_column : ∀ x ∈ core13, ∃ u ∈ incidences,
    Dense.le ⟨2,2,2,2⟩ u ∧ room u x = false := by decide +kernel

theorem occupied {u v x : Vec} (h : representative ⟨2,4,6,6⟩ u v x) : room u x = true := by
  obtain ⟨σ,m,d⟩ := h
  have k {L : List Vec} {v : Vec} (f : v ∈ L) : (!L.isEmpty) = true := by
    cases L with
    | nil => contradiction
    | cons => rfl
  change σ ∈ [id,swap0132] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  simp only [room,Bool.or_eq_true]
  rcases m with rfl|rfl
  · exact .inl (k d)
  exact .inr (k d)

variable {r : Vec} {A : Choice} {σ : Vec → Vec} {s : Family} {b : Int} {P : Board}

theorem allowed_pair (e : Deep.Extend A) (f : AllChoices r A)
    (m : σ ∈ rotations) (eq : σ r = ⟨2,4,6,6⟩) {u x : Vec} (hu : u ∈ incidences)
    (lu : Dense.le (σ (A 11)) u) (hx : x ∈ incidences) (lx : Dense.le (σ (A 13)) x) :
    room u x = true := by
  obtain ⟨v,rfl⟩ := Dense.inverse m u
  obtain ⟨y,rfl⟩ := Dense.inverse m x
  let J := fun n : Nat => if n=11 then v else y
  have ok (n : Nat) (t : n ∈ [11,13]) : J n ∈ incidences ∧ below (A n) (J n) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl
    · exact ⟨inc_back m hu,le_iff.mp ((le_rotate m).mp lu)⟩
    exact ⟨inc_back m hx,le_iff.mp ((le_rotate m).mp lx)⟩
  obtain ⟨K,g,h,k⟩ := e [11,13] J ok
  obtain ⟨τ,o,t,_⟩ := (f K g h σ m).2 (.inl eq)
  dsimp only at t
  rw [k 11 (by simp),k 13 (by simp),eq] at t
  rw [eq] at o
  exact occupied (v := σ (K 77)) ⟨τ,o,t⟩

def Narrow (a x : Vec) :=
  (3 ≤ a.a ∨ 3 ≤ a.b ∨ 3 ≤ a.c ∨ 3 ≤ a.d) ∧
  (a ∉ incidences → x = ⟨1,1,3,5⟩ ∨ x = ⟨1,1,5,3⟩)

theorem narrow2466 (e : Deep.Extend A) (f : AllChoices r A)
    (m : σ ∈ rotations) (eq : σ r = ⟨2,4,6,6⟩)
    (g : Geometry (σ (A 11))) (z : Forced (σ r) (σ (A 11)) (σ (A 13))) :
    Narrow (σ (A 11)) (σ (A 13)) := by
  let a := σ (A 11)
  let x := σ (A 13)
  by_cases w : a ∈ incidences
  · have u : ∀ v ∈ incidences, 3 ≤ v.a ∨ 3 ≤ v.b ∨ 3 ≤ v.c ∨ 3 ≤ v.d := by decide +kernel
    exact ⟨u _ w,fun h => (h w).elim⟩
  have hx : x ∈ core13 := z.2.2.1 w
  have hy : x ∈ incidences := z.2.1.resolve_left w
  have ok (u : Vec) (hu : u ∈ incidences) (l : Dense.le a u) :=
    allowed_pair e f m eq hu l hy (by unfold Dense.le x; omega)
  obtain ⟨b,hb,l⟩ := Dense.possible e m 11
  obtain ⟨d,hd,ad⟩ := deficient g hb l (fun j => w (by unfold a; rw [j]; exact hb))
  refine ⟨?_,fun _ => scarce d hd x hx (fun u t k => ok u t (enlarge ad k))⟩
  obtain ⟨u,t,v,bad⟩ := thin_column x hx
  change 3 ≤ a.a ∨ 3 ≤ a.b ∨ 3 ≤ a.c ∨ 3 ≤ a.d
  apply Classical.byContradiction
  intro no
  have k : Dense.le a ⟨2,2,2,2⟩ := by simp only [Dense.le]; omega
  have := ok _ t (enlarge k v)
  simp [bad] at this

def Refinement (s : Family) (b : Int) :=
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         Valid s b P ∧ Deep.Extend A ∧ AllChoices r A ∧
         (∃ σ ∈ rotations, Eight.Two (σ r)) ∧
         (Dense.Saturated s b P 11 ∨ Dense.Saturated s b P 13) ∧
         ∀ σ ∈ rotations, (σ r = ⟨2,4,6,6⟩ → Narrow (σ (A 11)) (σ (A 13))) ∧
           (σ r = ⟨3,3,6,6⟩ → Dense.Saturated s b P 11 ∧ Dense.Saturated s b P 13 ∧
             heavy (A 77) ∧ Mandatory77 s)

theorem refinement (cl : Clean s) (core : SixCore s b) (ne : s.a 15%3 ≠ s.a 30%3)
    (k : Eight.Restricted s b) (h : Frontier s b) : Refinement s b := by
  obtain ⟨c,d,cd,val,_,_,_,t,_,e,_,sat,g,f⟩ := h
  obtain ⟨col,dist⟩ := layout (m := false) ne cd cd (by simp)
  have off := split_empty cl core ne val
  have geo := geometry Wide.eleven (by decide) k.2.2.2.2.2.1 off
  refine ⟨c,d,val,e,f,t,sat,?_⟩
  intro σ m
  constructor
  · intro q
    exact narrow2466 e f m q (geo_rotate m geo) (g σ m (.inl q)).1
  intro q
  obtain ⟨i,j⟩ := (g σ m (.inr q)).2 q
  have a := composite77 e f m q
  exact ⟨i,j,a,literal77 col dist off a⟩

end NDCSGeneral.Q3.Ten
