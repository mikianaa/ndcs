import NDCSGeneral.Q3.AfterExclusion

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three Cells

/-- Keep the first projected tuple and drop classes already contained in a
compatible cylinder on a proper divisor. The order only compares active tags. -/
def Visible (s : Family) (b : Int) (i : Cell) (j u : Nat) :=
  CellUse s b i.row i.col j u ∧
  ∀ k t, CellUse s b i.row i.col k t → t ≤ u → t ∣ u → 31*t+k < 31*u+j →
    ¬InClass (s.a (k*t)) t (s.a (j*u))

noncomputable def size (s : Family) (b : Int) (i : Cell) := copies cellTags (Visible s b i)

noncomputable def raw (s : Family) (b : Int) (P : Board) (n : Nat) : Vec :=
  ⟨size s b P.a n,size s b P.b n,size s b P.c n,size s b P.d n⟩

variable {s : Family} {b : Int} {i : Cell} {N : Nat} {P : Board} {F G : Choice}

theorem first_visible (s : Family) (b : Int) (i : Cell) (y : Int) {j u : Nat}
    (a : CellUse s b i.row i.col j u) (e : InClass (s.a (j*u)) u y) :
    ∃ k t, Visible s b i k t ∧ t ≤ u ∧ InClass (s.a (k*t)) t y := by
  generalize eq : 31*u+j = z
  induction z using Nat.strongRecOn generalizing u j with
  | ind z ih =>
    by_cases h : Visible s b i j u
    · exact ⟨j,u,h,Nat.le_refl _,e⟩
    apply Classical.byContradiction
    intro no
    refine h ⟨a,?_⟩
    intro k t g l d lt sub
    have hit : InClass (s.a (k*t)) t y := Eq.trans (restrict d e) sub
    obtain ⟨j',t',h',le,e'⟩ := ih _ (by rw [←eq]; exact lt) g hit rfl
    exact no ⟨j',t',h',Nat.le_trans le l,e'⟩

theorem visible_grid (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (sur : Survives s b i.row i.col) :
    grid (entries cellTags N) requires (Pure.digits s) (primes 7 N) (fun z => Visible s b i z.1 z.2) := by
  apply project_grid (d := Prod.snd) (a := fun z => s.a (z.1*z.2))
  · intro y
    obtain ⟨j,u,_,hu,hs,hy⟩ := cell_cover cov cl hb h lim sur y
    obtain ⟨k,t,g,l,e⟩ := first_visible s b i y hs hy
    exact ⟨(k,t),entries_mem.mpr ⟨g.1.2.1,Nat.le_trans l hu⟩,g,e⟩
  intro z hz hs
  obtain ⟨p,hp,hd⟩ := atom_factor hs.1.1.1.1
  exact ⟨p,row5_support (entries_mem.mp hz).2 hs.1.1 hp hd,hd⟩

theorem visible_need (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (sur : Survives s b i.row i.col) (lim : Bound s N) {w : Nat → Nat}
    (cap : ∀ u, size s b i u ≤ w u) (small : ∀ u, w u ≤ 5) {r : Nat} (hr : 2 ≤ r)
    (loss : size s b i 7 + r ≤ 7) : Need r w N := by
  unfold Need
  intro m v n le τ ok
  have hv : v < m := by have := small 11; have := small 77; unfold v m; omega
  let A := fun z : Label => Visible s b i z.1 z.2
  let L := entries cellTags (11+n)
  have cnt (u) : Sieve.count L (fun j => A j ∧ j.2 = u) ≤ w u :=
    Nat.le_trans (fixed_count (N := 11+n) (U := Visible s b i) (tags := cellTags) u) (cap u)
  obtain ⟨x,y,g⟩ := retain (F := A) (L := L) (r := r) (m := m) (v := v) (Pure.digits s) (by omega) hv
    (Nat.le_trans (Nat.add_le_add_right (fixed_count (N := 11+n) (U := Visible s b i)
      (tags := cellTags) 7) r) loss)
    (by apply Nat.le_trans (Nat.add_le_add_right (cnt 11) m); have := small 11; unfold m; omega) (cnt 77)
  have bound : Bound s (11+n) := fun j hj => Nat.le_trans (lim j hj) le
  exact variants_grid (V := Visible s b i) hr hv g
    (visible_grid cov cl hb h bound sur) (fun _ _ f => f.1.1) cap ok

theorem raw_bound (off : ∀ n, more s b i.row n = 0) (n : Nat) :
    size s b i n + (1 - bit (s.mem n)) ≤ plain s b i n := by
  have sub : size s b i n ≤ copies cellTags (CellUse s b i.row i.col) n :=
    count_mono (fun _ h => h.1)
  have eq : copies cellTags (CellUse s b i.row i.col) n =
      bit (CellUse s b i.row i.col 1 n) + bit (CellUse s b i.row i.col 3 n) +
        Cells.col s b i.row i.col n := by
    let V := fun j => CellUse s b i.row i.col j n
    have cons (k : Nat) (L : List Nat) :
        Sieve.count (k::L) V = bit (V k) + Sieve.count L V := by
      by_cases h : V k <;> simp [Sieve.count,h,bit,Nat.add_comm]
    change Sieve.count [1,3,5,10,15,30] V = _
    simp only [cons,show Sieve.count [] V = 0 by rfl,Nat.add_zero,Cells.col,V,Nat.add_assoc]
  have a : bit (CellUse s b i.row i.col 1 n) ≤ bit (s.mem n) :=
    bit_mono fun h => by simpa using h.2.2.1
  have c : bit (CellUse s b i.row i.col 3 n) ≤ more s b i.row n :=
    bit_mono fun h => ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  rw [off] at c
  have := bit_le (s.mem n)
  unfold plain; omega

theorem all_visible (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (live : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G)
    (dom : ∀ n, below (raw s b P n) (allocate F G n)) : AllNeed (actual s b P) F G N := by
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Coord) (mem : e ∈ coords)
      (cap : ∀ n, size s b i n ≤ e (allocate F G n)) :
      Need (6-Cells.col s b i.row i.col 7) (midway F G e) N := by
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have a := raw_bound (i := i) (empty i hi) 7
    unfold plain at a
    apply visible_need (i := i) cov cl hb h (live i hi) lim
    · intro n; simpa only [allocate,mid_coord e mem,midway] using cap n
    · intro n
      have k := (tiny e mem (hf n) (hg n)).2
      rw [mid_coord e mem] at k
      exact k
    · omega
    omega
  exact ⟨cell (i := P.a) (by simp) Vec.a (by simp [coords]) (fun n => dom n Vec.a (by simp [coords])),
    cell (i := P.b) (by simp) Vec.b (by simp [coords]) (fun n => dom n Vec.b (by simp [coords])),
    cell (i := P.c) (by simp) Vec.c (by simp [coords]) (fun n => dom n Vec.c (by simp [coords])),
    cell (i := P.d) (by simp) Vec.d (by simp [coords]) (fun n => dom n Vec.d (by simp [coords]))⟩

end NDCSGeneral.Q3.After
