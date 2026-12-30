import NDCSGeneral.Q3.AfterPaid
import NDCSGeneral.Q3.Force11
import NDCSGeneral.Q3.Force13
import NDCSGeneral.Q3.Force77
import NDCSGeneral.Q3.Reduce3456
import NDCSGeneral.Q3.Reduce3555
import NDCSGeneral.Q3.Reduce4446

namespace NDCSGeneral.Q3.Eight
open Grid Twenty Pure After

set_option maxHeartbeats 1800000
variable {r u v x : Vec} {s : Family} {b : Int}

def Two (r : Vec) := r = ⟨2,4,6,6⟩ ∨ r = ⟨3,3,6,6⟩

theorem profiles (m : Remaining r u) (h : Branch r u v x) : ∃ σ ∈ rotations, Two (σ r) := by
  obtain ⟨σ,t,d⟩ := m.2
  have a := rotate t h
  refine ⟨σ,t,?_⟩
  rcases d with g|g|g|g|g
  · exact Or.inl g.1
  · exact Or.inr g.1
  · rw [g.1] at a; exact False.elim (initial3456 a)
  · rw [g.1] at a; exact False.elim (initial3555 a)
  rw [g.1] at a; exact False.elim (initial4446 a)

def Listed (r u v x : Vec) :=
  (r = ⟨2,4,6,6⟩ → x ∈ final2466 u) ∧
  (r = ⟨3,3,6,6⟩ → x ∈ at3366 u ∧ x ∈ final3366 u) ∧
  v ∈ filter00 r u x ∧ v ∈ filter01 r u x ∧ v ∈ filter02 r u x ∧
  v ∈ filter10 r u x ∧ v ∈ filter11 r u x ∧ v ∈ filter12 r u x ∧
  v ∈ filter20 r u x ∧ v ∈ filter21 r u x ∧ v ∈ filter22 r u x

theorem listed_all (h : Branch r u v x) : Listed r u v x := by
  refine ⟨?_,?_,guard00 h,guard01 h,guard02 h,guard10 h,guard11 h,guard12 h,
    guard20 h,guard21 h,guard22 h⟩
  · rintro rfl; exact finish2466 h
  rintro rfl; exact ⟨initial3366 h,finish3366 h⟩

def Checked (r u v x : Vec) :=
  (∀ σ ∈ rotations, Listed (σ r) (σ u) (σ v) (σ x)) ∧
  ∃ F G M, Allowed false F ∧ Allowed false G ∧ allocate F G 11 = u ∧
    allocate F G 77 = v ∧ allocate F G 13 = x ∧ AllNeed r F G M ∧
    AllGroups r F G M ∧ AllSavings r F G M

theorem checked (h : Branch r u v x) : Checked r u v x := by
  refine ⟨fun _ m => listed_all (rotate m h),?_⟩
  obtain ⟨F,G,M,f,g,a,c,d,n⟩ := h
  have e := weighted f g (adaptive n)
  exact ⟨F,G,M,f,g,a,c,d,n,all_groups f g e,all_savings f g e⟩

def Restricted (s : Family) (b : Int) :=
  s.mem 7 ∧ s.mem 35 ∧ s.mem 70 ∧ s.mem 105 ∧ s.mem 210 ∧ s.mem 11 ∧ s.mem 13 ∧
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         c%5 ≠ d%5 ∧ Valid s b P ∧ Literal s b P ∧ Pure.Losses s b P ∧ Needed s b P ∧
         (∃ σ ∈ rotations, Two (σ r)) ∧ A 77 ≠ zeroW ∧
         (∀ u ∈ incidences, below (A 11) u → ∀ v ∈ incidences, below (A 77) v →
           ∀ x ∈ incidences, below (A 13) x → Checked r u v x) ∧
         ∃ F G M, Allowed false F ∧ Allowed false G ∧ Padded s b P F G ∧
           Bound s M ∧ Demand r F G M ∧ Twenty.Remaining r (allocate F G 11) ∧
           AllNeed r F G M ∧ AllAdaptive r F G M ∧ Weighted r F G M ∧
           AllGroups r F G M ∧ AllSavings r F G M ∧ AllAdaptive r A A M

theorem tighten (cov : Covers s) (cl : Clean s) (core : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (h : Seven.TightPure s b) : Restricted s b := by
  obtain ⟨sv,a,g,j,k,c,d,cd,val,lit,el,need,F,G,M,hf,hg,p,lim,old,rem,alln,ad,w⟩ := h
  let P := board (s.a 15) (s.a 30) c d d
  have off := split_empty cl core ne val
  have orig : Branch (actual s b P) (allocate F G 11) (allocate F G 77) (allocate F G 13) :=
    ⟨F,G,M,hf,hg,rfl,rfl,rfl,alln⟩
  obtain ⟨σ,hs,t⟩ := profiles rem orig
  have hb := core.2.2.1
  have at5 := core.2.2.2.1
  refine ⟨sv,a,g,j,k,?_,?_,c,d,cd,val,lit,el,need,⟨σ,hs,t⟩,?_,?_,
    F,G,M,hf,hg,p,lim,old,rem,alln,ad,w,all_groups hf hg w,all_savings hf hg w,?_⟩
  · apply Classical.byContradiction
    intro no
    have z := move11 hs (miss11 cov cl hb at5 lim val off hf hg p orig no)
    rcases t with e|e
    · rw [e] at z; exact mandatory11 z
    rw [e] at z; exact routes3366_11 z
  · apply Classical.byContradiction
    intro no
    have z := move13 hs (miss13 cov cl hb at5 lim val off hf hg p orig no)
    rcases t with e|e
    · rw [e] at z; exact mandatory13 z
    rw [e] at z; exact routes3366_13 z
  · intro no
    have z := empty_rotate hs (empty_of_zero cov cl hb at5 lim val off hf hg p no)
    rcases t with e|e
    · rw [e] at z; exact need77 z
    rw [e] at z; exact zeroCases3366 z
  · intro u hu lu v hv lv x hx lx
    exact checked (complete cov cl hb at5 lim val off hf hg p u hu lu v hv lv x hx lx)
  apply adaptive
  apply all_small cov cl hb at5 lim val off
  · intro n e he
    rw [allocate,mid_self]
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (raw_padded off p n e he))
      (tiny e he (hf n) (hg n)).2
  intro n
  rw [allocate,mid_self]
  exact fun _ _ => Nat.le_refl _

structure RemainingP6 : Prop where
  centre : ∀ s, Clean s → NoSix s → ∀ b, Parity s b → ¬AtFive s b →
    Forward.LiveCentre s b → ¬Covers s
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → Seven.TightPure s b → Restricted s b → ¬Covers s

theorem remaining (h : RemainingP6) : Seven.RemainingP6 := by
  refine ⟨h.centre,?_⟩
  intro s cl ns b core ne eq live t cov
  exact h.pure s cl ns b core ne eq live t (tighten cov cl core ne t) cov

theorem p6_reduced (h : RemainingP6) : P6 := Seven.p6_reduced (remaining h)

theorem q3_reduced (h : RemainingP6) (i : Inputs) : Target :=
  q3_of_inputs (p6_reduced h) Three.triple_repeat i

end NDCSGeneral.Q3.Eight
