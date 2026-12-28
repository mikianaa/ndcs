import NDCSGeneral.Q3.Rigidity

namespace NDCSGeneral.Q3.Dense
open Grid Twenty Pure After Cells
set_option maxHeartbeats 2200000

variable {s : Family} {b c d : Int} {p j : Nat} {P : Board}

def sum (v : Vec) := v.a+v.b+v.c+v.d

noncomputable def uses (s : Family) (b : Int) (P : Board) (p j : Nat) :=
  bit (Visible s b P.a j p) + bit (Visible s b P.b j p) +
  bit (Visible s b P.c j p) + bit (Visible s b P.d j p)

theorem use_le {v : Vec} (h : FitsSlot s b P j p v) : uses s b P p j ≤ sum v :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (slot_bit (fun x => h.1 x.1)) (slot_bit (fun x => h.2.1 x.1)))
    (slot_bit (fun x => h.2.2.1 x.1))) (slot_bit (fun x => h.2.2.2 x.1))

theorem use_mem (h : 0 < uses s b P p j) : s.mem (j*p) := by
  apply Classical.byContradiction
  intro n
  have x (i : Cell) : ¬Visible s b i j p := fun v => n v.1.2.2.1
  simp [uses,bit,x] at h

def Saturated (s : Family) (b : Int) (P : Board) (p : Nat) :=
  raw s b P p ∈ incidences ∧ uses s b P p 5 = 2 ∧ uses s b P p 10 = 2 ∧
    uses s b P p 15 = 1 ∧ uses s b P p 30 = 1 ∧
    s.mem (5*p) ∧ s.mem (10*p) ∧ s.mem (15*p) ∧ s.mem (30*p) ∧
    ∀ y ∈ incidences, below (raw s b P p) y → y = raw s b P p

theorem saturated (col : Columns false P) (dist : Distinct P) (off : Vacant s b P)
    (h : raw s b P p ∈ incidences) : Saturated s b P p := by
  have all : ∀ v ∈ incidences, sum v = 10 := by decide +kernel
  have x (j : Nat) (m : 5 ∣ j) : uses s b P p j ≤ 2 := by
    obtain ⟨v,hv,z⟩ := column_slot s b col m p
    exact Nat.le_trans (use_le z) ((by decide : ∀ t ∈ targets false, sum t ≤ 2) v hv)
  have y (j : Nat) (m : 5 ∣ j) (l : 3 ∣ j) : uses s b P p j ≤ 1 := by
    obtain ⟨v,hv,z⟩ := point_slot s b dist m l p
    exact Nat.le_trans (use_le z) ((by decide : ∀ t ∈ Grid.spots, sum t ≤ 1) v hv)
  have eq : uses s b P p 5 + uses s b P p 10 + uses s b P p 15 + uses s b P p 30 = 6 := by
    have m := all _ h
    simp only [sum,raw,count_eq (i := P.a) (off _ (by simp) p),
      count_eq (i := P.b) (off _ (by simp) p),count_eq (i := P.c) (off _ (by simp) p),
      count_eq (i := P.d) (off _ (by simp) p)] at m
    have o (i : Cell) := bit_le (Visible s b i 1 p)
    have := o P.a; have := o P.b; have := o P.c; have := o P.d
    have := x 5 (by decide); have := x 10 (by decide)
    have := y 15 (by decide) (by decide); have := y 30 (by decide) (by decide)
    unfold uses at *; omega
  have := x 5 (by decide); have := x 10 (by decide)
  have := y 15 (by decide) (by decide); have := y 30 (by decide) (by decide)
  refine ⟨h,by omega,by omega,by omega,by omega,use_mem (P := P) (b := b) (by omega),
    use_mem (P := P) (b := b) (by omega),use_mem (P := P) (b := b) (by omega),
    use_mem (P := P) (b := b) (by omega),?_⟩
  have unique : ∀ a ∈ incidences, ∀ v ∈ incidences, le a v → v=a := by decide +kernel
  exact fun v hv l => unique _ h v hv (le_iff.mpr l)

def Necessary (s : Family) (b : Int) :=
  ∃ c d, let P := board (s.a 15) (s.a 30) c d d
         let r := actual s b P
         let A := raw s b P
         c%5 ≠ d%5 ∧ Valid s b P ∧ Literal s b P ∧ Pure.Losses s b P ∧ Needed s b P ∧
         (∃ σ ∈ rotations, Eight.Two (σ r)) ∧ A 77 ≠ zeroW ∧ Deep.Extend A ∧ Deep.FitsBoard r A ∧
         (Saturated s b P 11 ∨ Saturated s b P 13) ∧
         ∀ σ ∈ rotations, Eight.Two (σ r) →
           Forced (σ r) (σ (A 11)) (σ (A 13)) ∧
           (σ r = ⟨3,3,6,6⟩ → Saturated s b P 11 ∧ Saturated s b P 13)

theorem necessary (cov : Covers s) (cl : Clean s) (core : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (h : Eight.Restricted s b) : Necessary s b := by
  have u := h.2.2.2.2.2.1
  have x := h.2.2.2.2.2.2.1
  obtain ⟨c,d,cd,val,lit,lo,need,t,nn,e,f⟩ := Deep.live cov cl core ne h
  let P := board (s.a 15) (s.a 30) c d d
  have off := split_empty cl core ne val
  obtain ⟨col,dist⟩ := layout (m := false) ne cd cd (by simp)
  have pair (σ : Vec → Vec) (m : σ ∈ rotations) (k : Eight.Two (σ (actual s b P))) :=
    force (geo_rotate m (geometry Wide.eleven (by decide) u off))
      (geo_rotate m (geometry thirteen (by decide) x off))
      (possible e m 11) (possible e m 13) k (together e f m)
  have sat {p : Nat} {σ : Vec → Vec} (m : σ ∈ rotations) (a : σ (raw s b P p) ∈ incidences) :=
    saturated col dist off (inc_back m a)
  refine ⟨c,d,cd,val,lit,lo,need,t,nn,e,f,?_,?_⟩
  · obtain ⟨σ,m,k⟩ := t
    exact (pair σ m k).2.1.imp (sat m) (sat m)
  intro σ m k
  have g := pair σ m k
  exact ⟨g,fun eq => ⟨sat m (g.1 eq).1,sat m (g.1 eq).2⟩⟩

end NDCSGeneral.Q3.Dense
