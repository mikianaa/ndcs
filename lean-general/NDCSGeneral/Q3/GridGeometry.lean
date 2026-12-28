import NDCSGeneral.Q3.GridDemand
import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells Classical

structure Cell where
  row : Int
  col : Int

structure Board where
  a : Cell
  b : Cell
  c : Cell
  d : Cell

def Valid (s : Family) (b : Int) (P : Board) :=
  ∀ i ∈ [P.a,P.b,P.c,P.d], Survives s b i.row i.col

def Different (x y : Cell) :=
  x.row%3 ≠ y.row%3 ∨ x.col%5 ≠ y.col%5

def Distinct (P : Board) :=
  Different P.a P.b ∧ Different P.a P.c ∧ Different P.a P.d ∧
  Different P.b P.c ∧ Different P.b P.d ∧ Different P.c P.d

def Columns (m : Bool) (P : Board) :=
  P.a.col%5 ≠ P.c.col%5 ∧ P.a.col%5 ≠ P.d.col%5 ∧
  P.b.col%5 ≠ P.c.col%5 ∧ P.b.col%5 ≠ P.d.col%5 ∧
  (m = true → P.c.col%5 ≠ P.d.col%5)

def FitsSlot (s : Family) (b : Int) (P : Board) (j u : Nat) (v : Vec) :=
  (CellUse s b P.a.row P.a.col j u → 1 ≤ v.a) ∧
  (CellUse s b P.b.row P.b.col j u → 1 ≤ v.b) ∧
  (CellUse s b P.c.row P.c.col j u → 1 ≤ v.c) ∧
  (CellUse s b P.d.row P.d.col j u → 1 ≤ v.d)

variable {s : Family} {b : Int} {P : Board} {m : Bool} {j u : Nat}

theorem column_slot (s : Family) (b : Int) (c : Columns m P) (hj : 5 ∣ j) (u : Nat) :
    ∃ v ∈ targets m, FitsSlot s b P j u v := by
  let f := fun x : Cell => CellUse s b x.row x.col j u
  have excl (x y : Cell) (h : x.col%5 ≠ y.col%5) (a : f x) (d : f y) : False :=
    h (cell_column_unique a d hj)
  obtain ⟨ac,ad,bc,bd,cd⟩ := c
  by_cases a : f P.a
  · exact ⟨⟨1,1,0,0⟩,by cases m <;> simp [targets],fun _ => by decide,fun _ => by decide,
      fun z => (excl _ _ ac a z).elim,fun z => (excl _ _ ad a z).elim⟩
  by_cases d : f P.b
  · exact ⟨⟨1,1,0,0⟩,by cases m <;> simp [targets],fun _ => by decide,fun _ => by decide,
      fun z => (excl _ _ bc d z).elim,fun z => (excl _ _ bd d z).elim⟩
  cases m with
  | false => exact ⟨⟨0,0,1,1⟩,by decide,fun z => (a z).elim,fun z => (d z).elim,
      fun _ => by decide,fun _ => by decide⟩
  | true =>
    by_cases e : f P.c
    · exact ⟨⟨0,0,1,0⟩,by decide,fun z => (a z).elim,fun z => (d z).elim,
        fun _ => by decide,fun z => (excl _ _ (cd rfl) e z).elim⟩
    exact ⟨⟨0,0,0,1⟩,by decide,fun z => (a z).elim,fun z => (d z).elim,
      fun z => (e z).elim,fun _ => by decide⟩

theorem point_slot (s : Family) (b : Int) (c : Distinct P) (hj : 5 ∣ j) (ht : 3 ∣ j) (u : Nat) :
    ∃ v ∈ spots, FitsSlot s b P j u v := by
  let f := fun x : Cell => CellUse s b x.row x.col j u
  have excl (x y : Cell) (h : Different x y) (a : f x) (d : f y) : False :=
    h.elim (fun ne => ne (cell_ternary_unique a d ht)) (fun ne => ne (cell_column_unique a d hj))
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := c
  by_cases a : f P.a
  · exact ⟨⟨1,0,0,0⟩,by decide,fun _ => by decide,fun z => (excl _ _ ab a z).elim,
      fun z => (excl _ _ ac a z).elim,fun z => (excl _ _ ad a z).elim⟩
  by_cases d : f P.b
  · exact ⟨⟨0,1,0,0⟩,by decide,fun z => (a z).elim,fun _ => by decide,
      fun z => (excl _ _ bc d z).elim,fun z => (excl _ _ bd d z).elim⟩
  by_cases e : f P.c
  · exact ⟨⟨0,0,1,0⟩,by decide,fun z => (a z).elim,fun z => (d z).elim,
      fun _ => by decide,fun z => (excl _ _ cd e z).elim⟩
  exact ⟨⟨0,0,0,1⟩,by decide,fun z => (a z).elim,fun z => (d z).elim,
    fun z => (e z).elim,fun _ => by decide⟩

noncomputable def plain (s : Family) (b : Int) (i : Cell) (n : Nat) :=
  1 + Cells.col s b i.row i.col n

def Padded (s : Family) (b : Int) (P : Board) (F G : Choice) :=
  ∀ n, plain s b P.a n ≤ midway F G Vec.a n ∧ plain s b P.b n ≤ midway F G Vec.b n ∧
    plain s b P.c n ≤ midway F G Vec.c n ∧ plain s b P.d n ≤ midway F G Vec.d n

theorem slot_bit {p : Prop} {k : Nat} (h : p → 1 ≤ k) : bit p ≤ k := by
  unfold bit; split
  · exact h ‹_›
  exact Nat.zero_le _

theorem slot_sum (i : Cell) {x y v w : Nat}
    (e : CellUse s b i.row i.col 5 u → 1 ≤ x)
    (f : CellUse s b i.row i.col 10 u → 1 ≤ y)
    (g : CellUse s b i.row i.col 15 u → 1 ≤ v)
    (h : CellUse s b i.row i.col 30 u → 1 ≤ w) :
    plain s b i u ≤ avg (doubled x v) (doubled y w) := by
  have := slot_bit e; have := slot_bit f; have := slot_bit g; have := slot_bit h
  unfold plain Cells.col avg doubled; omega

theorem pad (s : Family) (b : Int) (c : Columns m P) (d : Distinct P) :
    ∃ F G, Allowed m F ∧ Allowed m G ∧ Padded s b P F G := by
  let x := fun n => choose (column_slot s b c (j := 5) (by decide) n)
  let y := fun n => choose (column_slot s b c (j := 10) (by decide) n)
  let v := fun n => choose (point_slot s b d (j := 15) (by decide) (by decide) n)
  let w := fun n => choose (point_slot s b d (j := 30) (by decide) (by decide) n)
  have hx (n) : x n ∈ targets m ∧ FitsSlot s b P 5 n (x n) := choose_spec (column_slot s b c (j := 5) (by decide) n)
  have hy (n) : y n ∈ targets m ∧ FitsSlot s b P 10 n (y n) := choose_spec (column_slot s b c (j := 10) (by decide) n)
  have hv (n) : v n ∈ spots ∧ FitsSlot s b P 15 n (v n) := choose_spec (point_slot s b d (j := 15) (by decide) (by decide) n)
  have hw (n) : w n ∈ spots ∧ FitsSlot s b P 30 n (w n) := choose_spec (point_slot s b d (j := 30) (by decide) (by decide) n)
  have mem {a z : Vec} (ha : a ∈ targets m) (hz : z ∈ spots) : corner a z ∈ options m :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
  refine ⟨fun n => corner (x n) (v n),fun n => corner (y n) (w n),
    fun n => mem (hx n).1 (hv n).1,fun n => mem (hy n).1 (hw n).1,?_⟩
  intro n
  obtain ⟨a,b',c',d'⟩ := (hx n).2
  obtain ⟨e,f,g,h⟩ := (hy n).2
  obtain ⟨i,j,k,l⟩ := (hv n).2
  obtain ⟨o,p,q,r⟩ := (hw n).2
  exact ⟨slot_sum _ a e i o,slot_sum _ b' f j p,slot_sum _ c' g k q,slot_sum _ d' h l r⟩

theorem cannot_pay {F G : Choice} {R : Vec} {M : Nat} (hf : Allowed m F) (hg : Allowed m G)
    (h : Demand R F G M) (t : Cheap m R) : False := by
  obtain ⟨w,a⟩ := t
  have l := demand_lower h w (262137+M) (by omega)
  have k := midway_offer R w F G (strip 7 (262137+M))
  have u := a F hf M
  have v := a G hg M
  omega

end NDCSGeneral.Q3.Grid
