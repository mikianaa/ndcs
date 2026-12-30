import NDCSGeneral.Q3.Slim

namespace NDCSGeneral.Q3.Dense
open Grid Twenty Pure After Cells Sieve DP Three
set_option maxHeartbeats 2000000
variable {s : Family} {b r z c d : Int} {p : Nat} {P : Board} {i h : Cell}

theorem thirteen : Leaf 13 := by
  have m : 13 ∈ strip 11 2 := by rw [strip_segment (by decide)]; decide +kernel
  exact ⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩

theorem no_three (off : more s b i.row p = 0) : ¬CellUse s b i.row i.col 3 p := by
  intro j
  have a : Extra s b i.row p := ⟨j.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1⟩
  simp [more,bit,a] at off

theorem count_eq (off : more s b i.row p = 0) :
    After.size s b i p = bit (Visible s b i 1 p) + bit (Visible s b i 5 p) +
    bit (Visible s b i 10 p) + bit (Visible s b i 15 p) + bit (Visible s b i 30 p) := by
  let F := fun k => Visible s b i k p
  have cons (k : Nat) (L : List Nat) :
      Sieve.count (k::L) F = bit (F k) + Sieve.count L F := by
    by_cases a : F k <;> simp [Sieve.count,a,bit,Nat.add_comm]
  have j : ¬F 3 := fun a => no_three (i := i) off a.1
  change Sieve.count [1,3,5,10,15,30] F = _
  simp only [cons,show Sieve.count [] F = 0 by rfl,show bit (F 3) = 0 by simp [bit,j],
    Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  rfl

theorem base_visible (hp : Leaf p) (ne : 5 ≠ p) (m : s.mem p) (b : Int) (i : Cell) :
    Visible s b i 1 p := by
  have out : Outside p := ⟨hp.ordinary,fun e => ne (leaf_eq leaf5 hp e)⟩
  refine ⟨⟨out,by decide,by simpa using m,by intro; omega,by intro; omega,by intro; omega⟩,?_⟩
  intro k t g _ dv lt
  have e := g.1.1.1
  have := hp.2 t dv
  have := g.2.1
  simp [cellTags] at this
  omega

theorem swap_visible (hp : Leaf p) (off : more s b h.row p = 0)
    (eq : i.col = h.col) {j : Nat} (l : j=5 ∨ j=10) (v : Visible s b i j p) :
    Visible s b h j p := by
  have nr : ¬3 ∣ j := by omega
  have a := v.1
  simp only [CellUse,nr,eq,false_implies, true_and] at a
  refine ⟨by simpa only [CellUse,nr,false_implies,true_and] using a,?_⟩
  intro k t g u dv lt
  have e := g.1.1.1
  have := hp.2 t dv
  have et : t=p := by omega
  subst t
  have nt : k ≠ 3 := by rintro rfl; exact no_three (i := h) off g
  have := g.2.1
  simp [cellTags] at this
  have no : ¬3 ∣ k := by omega
  apply v.2 k p _ u dv lt
  simp only [CellUse,no,eq,false_implies,true_and] at g ⊢
  exact g

theorem column_five (hp : Leaf p) (ne : 5 ≠ p) (m : s.mem p)
    (a : more s b i.row p = 0) (u : more s b h.row p = 0) (eq : i.col=h.col)
    (t : After.size s b i p = 5) : 3 ≤ After.size s b h p := by
  rw [count_eq (i := i) a] at t
  rw [count_eq (i := h) u,show bit (Visible s b h 1 p) = 1 by simp [bit,base_visible hp ne m]]
  have x := bit_mono (swap_visible hp u eq (.inl rfl))
  have y := bit_mono (swap_visible hp u eq (.inr rfl))
  have v (k : Nat) := bit_le (Visible s b i k p)
  have := v 1; have := v 15; have := v 30
  omega

theorem geometry (hp : Leaf p) (ne : 5 ≠ p) (m : s.mem p)
    (off : Vacant s b (board r z c d d)) :
    Geometry (raw s b (board r z c d d) p) := by
  let P := board r z c d d
  have o (i : Cell) (h : i ∈ [P.a,P.b,P.c,P.d]) := off _ h p
  have one (i : Cell) (h : i ∈ [P.a,P.b,P.c,P.d]) : 1 ≤ After.size s b i p := by
    rw [count_eq (i := i) (o i h),show bit (Visible s b i 1 p) = 1 by simp [bit,base_visible hp ne m]]
    omega
  have cc (i h : Cell) (a : i ∈ [P.a,P.b,P.c,P.d]) (v : h ∈ [P.a,P.b,P.c,P.d]) :=
    column_five (i := i) (h := h) hp ne m (o i a) (o h v)
  exact ⟨one P.a (by simp),one P.b (by simp),one P.c (by simp),one P.d (by simp),
    cc P.a P.b (by simp) (by simp) rfl,cc P.b P.a (by simp) (by simp) rfl,
    cc P.c P.d (by simp) (by simp) rfl,cc P.d P.c (by simp) (by simp) rfl⟩

end NDCSGeneral.Q3.Dense
