import NDCSGeneral.Q3.VisiblePrime

namespace NDCSGeneral.Q3.Dense
open Grid Twenty Pure After
set_option maxHeartbeats 3000000
variable {a b u x r : Vec} {A : Choice} {σ : Vec → Vec}

theorem le_iff : le a b ↔ below a b := by
  constructor
  · intro h e m
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> unfold le at h <;> omega
  intro h
  exact ⟨h Vec.a (by simp [coords]),h Vec.b (by simp [coords]),
    h Vec.c (by simp [coords]),h Vec.d (by simp [coords])⟩

theorem le_rotate (m : σ ∈ rotations) : le (σ a) (σ b) ↔ le a b := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [le,id,swap0132,swap1023,swap1032,swap2301,swap2310,swap3201,swap3210] <;> grind

theorem geo_rotate (m : σ ∈ rotations) (g : Geometry a) : Geometry (σ a) := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Geometry,id,swap0132,swap1023,swap1032,swap2301,swap2310,swap3201,swap3210] at * <;> grind

theorem inverse (m : σ ∈ rotations) (x : Vec) : ∃ y, σ y = x := by
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨x,rfl⟩
  · exact ⟨swap0132 x,rfl⟩
  · exact ⟨swap1023 x,rfl⟩
  · exact ⟨swap1032 x,rfl⟩
  · exact ⟨swap2301 x,rfl⟩
  · exact ⟨swap3201 x,rfl⟩
  · exact ⟨swap2310 x,rfl⟩
  exact ⟨swap3210 x,rfl⟩

theorem inc_rotate (m : σ ∈ rotations) (h : x ∈ incidences) : σ x ∈ incidences := by
  have all : ∀ t ∈ rotations, ∀ z ∈ incidences, t z ∈ incidences := by decide +kernel
  exact all _ m _ h

def PossibleAt (a : Vec) := ∃ u ∈ incidences, le a u

theorem possible (e : Deep.Extend A) (m : σ ∈ rotations) (n : Nat) :
    PossibleAt (σ (A n)) := by
  obtain ⟨K,t,l,_⟩ := e [] A (by simp)
  exact ⟨_,inc_rotate m (t n),(le_rotate m).mpr (le_iff.mpr (l n))⟩

def Together (r a b : Vec) :=
  ∀ u ∈ incidences, le a u → ∀ x ∈ incidences, le b x →
    (r = ⟨2,4,6,6⟩ → x ∈ final2466 u) ∧ (r = ⟨3,3,6,6⟩ → x ∈ final3366 u)

theorem together (e : Deep.Extend A) (f : Deep.FitsBoard r A) (m : σ ∈ rotations) :
    Together (σ r) (σ (A 11)) (σ (A 13)) := by
  intro u hu lu x hx lx
  obtain ⟨v,rfl⟩ := inverse m u
  obtain ⟨y,rfl⟩ := inverse m x
  let J := fun n : Nat => if n=11 then v else y
  have ok (n : Nat) (t : n ∈ [11,13]) : J n ∈ incidences ∧ below (A n) (J n) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl
    · exact ⟨inc_back m hu,le_iff.mp ((le_rotate m).mp lu)⟩
    exact ⟨inc_back m hx,le_iff.mp ((le_rotate m).mp lx)⟩
  obtain ⟨K,g,h,k⟩ := e [11,13] J ok
  have t := (f K g h σ m).1
  rw [k 11 (by simp),k 13 (by simp)] at t
  exact ⟨t.1,fun z => (t.2.1 z).2⟩

theorem enlarge {d : Vec} (l : le a d) (h : le d x) : le a x := by unfold le at *; omega

def Forced (r a b : Vec) :=
  (r = ⟨3,3,6,6⟩ → a ∈ incidences ∧ b ∈ incidences) ∧
  (a ∈ incidences ∨ b ∈ incidences) ∧
  (a ∉ incidences → b ∈ core13) ∧ (b ∉ incidences → a ∈ core11)

theorem force (g : Geometry a) (h : Geometry b) (ma : PossibleAt a) (mb : PossibleAt b)
    (t : Eight.Two r) (k : Together r a b) : Forced r a b := by
  obtain ⟨u,hu,lu⟩ := ma
  obtain ⟨x,hx,lx⟩ := mb
  have sa (n : a ∉ incidences) := deficient g hu lu (fun e => n (e.symm ▸ hu))
  have sb (n : b ∉ incidences) := deficient h hx lx (fun e => n (e.symm ▸ hx))
  have both (eq : r = ⟨3,3,6,6⟩) : a ∈ incidences ∧ b ∈ incidences := by
    constructor
    · apply Classical.byContradiction
      intro no
      obtain ⟨d,m,l⟩ := sa no
      exact loose3366_11 d m x hx (fun i hi s => (k i hi (enlarge l s) x hx lx).2 eq)
    apply Classical.byContradiction
    intro no
    obtain ⟨d,m,l⟩ := sb no
    exact loose3366_13 d m u hu (fun i hi s => (k u hu lu i hi (enlarge l s)).2 eq)
  have ax (no : a ∉ incidences) (j : Vec) (mj : j ∈ incidences) (l : le b j) : j ∈ core13 := by
    have eq := t.resolve_right (fun z => no (both z).1)
    obtain ⟨d,m,i⟩ := sa no
    exact loose2466_11 d m j mj (fun v hv s => (k v hv (enlarge i s) j mj l).1 eq)
  have one : a ∈ incidences ∨ b ∈ incidences := by
    by_cases i : a ∈ incidences
    · exact .inl i
    right; apply Classical.byContradiction
    intro j
    obtain ⟨d,m,l⟩ := sb j
    obtain ⟨w,v,y,bad,_⟩ := more_choices d m
    exact bad (ax i w v (enlarge l y))
  refine ⟨both,one,fun n => ax n _ (one.resolve_left n) (by unfold le; omega),?_⟩
  intro n
  have eq := t.resolve_right (fun z => n (both z).2)
  obtain ⟨d,m,i⟩ := sb n
  have u' := one.resolve_right n
  exact loose2466_13 d m a u' (fun v hv s => (k a u' (by unfold le; omega) v hv (enlarge i s)).1 eq)

end NDCSGeneral.Q3.Dense
