import NDCSGeneral.Q3.GridGeometry
import NDCSGeneral.Q3.GridMixed

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {s : Family} {b r z : Int} {P : Board} {m : Bool} {M : Nat} {F G : Choice}

def Vacant (s : Family) (b : Int) (P : Board) :=
  ∀ i ∈ [P.a,P.b,P.c,P.d], ∀ u, more s b i.row u = 0

theorem cell_demand (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) {i : Cell} (sur : Survives s b i.row i.col)
    (off : ∀ u, more s b i.row u = 0) (e : Vec → Nat)
    (hx : e (F 7) ≤ 5) (hy : e (G 7) ≤ 5) (pad' : ∀ n, plain s b i n ≤ midway F G e n) :
    rowDemand (7-avg (e (F 7)) (e (G 7))) (midway F G e) M := by
  have cap (n) : copies cellTags (CellUse s b i.row i.col) n ≤ midway F G e n := by
    apply Nat.le_trans (single_use ..)
    rw [profile,off,Nat.add_zero]; exact pad' _
  have l := cap 7
  unfold midway avg at l
  apply retained_cell cov cl hb h sur lim cap <;> unfold avg <;> omega

theorem board_demand (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) (v : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed m F) (hg : Allowed m G) (p : Padded s b P F G) :
    Demand (remain (F 7) (G 7)) F G M := by
  obtain ⟨a,c,d,e⟩ := option_bound (hf 7)
  obtain ⟨f,g,i,j⟩ := option_bound (hg 7)
  exact ⟨cell_demand cov cl hb h lim (v P.a (by simp)) (empty _ (by simp)) Vec.a a f (fun n => (p n).1),
    cell_demand cov cl hb h lim (v P.b (by simp)) (empty _ (by simp)) Vec.b c g (fun n => (p n).2.1),
    cell_demand cov cl hb h lim (v P.c (by simp)) (empty _ (by simp)) Vec.c d i (fun n => (p n).2.2.1),
    cell_demand cov cl hb h lim (v P.d (by simp)) (empty _ (by simp)) Vec.d e j (fun n => (p n).2.2.2)⟩

theorem mixed_impossible (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (v : Valid s b P) (empty : Vacant s b P) (col : Columns true P) (d : Distinct P) : False := by
  obtain ⟨F,G,hf,hg,p⟩ := pad s b col d
  obtain ⟨N,lim⟩ := s.finite
  exact cannot_pay hf hg (board_demand cov cl hb h lim v empty hf hg p) (mixed_prices (hf 7) (hg 7))

theorem two_live (sz : width s b r = 2) :
    ∃ c d, Survives s b r c ∧ Survives s b r d ∧ c%5 ≠ d%5 := by
  change (survivors s b r).length = 2 at sz
  obtain ⟨c,d,h⟩ : ∃ c d, survivors s b r = [c,d] := by
    generalize survivors s b r = L at *
    cases L with
    | nil => simp at sz
    | cons c L =>
      cases L with
      | nil => simp at sz
      | cons d L => simp at sz; exact ⟨c,d,by simp [sz]⟩
  obtain ⟨nd,u⟩ := surv_mem h
  obtain ⟨a,x⟩ := u c (by simp)
  obtain ⟨g,y⟩ := u d (by simp)
  exact ⟨c,d,x,y,by simp at nd; rwa [a,g]⟩

theorem core_digits (h : SixCore s b) : Row s (s.a 15) ∧ Row s (s.a 30) := by
  have := h.2.2.2.2.1.2.2.1
  have := h.2.2.2.2.2.1.2.2.1
  constructor <;> intro _ <;> omega

theorem core15 (h : SixCore s b) : Slot s b (s.a 15) 3 5 :=
  ⟨h.2.2.2.2.1.1,by intros; omega,fun _ => rfl⟩

theorem core30 (h : SixCore s b) : Slot s b (s.a 30) 6 5 :=
  ⟨h.2.2.2.2.2.1.1,fun _ => h.2.2.2.2.2.1.2.1 (by decide),fun _ => rfl⟩

def board (r z c d e : Int) : Board := ⟨⟨r,c⟩,⟨z,c⟩,⟨r,d⟩,⟨z,e⟩⟩

theorem layout {c d e : Int} (ne : r%3 ≠ z%3) (cd : c%5 ≠ d%5) (ce : c%5 ≠ e%5)
    (de : m = true → d%5 ≠ e%5) :
    Columns m (board r z c d e) ∧ Distinct (board r z c d e) :=
  ⟨⟨cd,ce,cd,ce,de⟩,.inl ne,.inr cd,.inl ne,.inl (Ne.symm ne),.inr ce,.inl ne⟩

theorem split_empty (cl : Clean s) (h : SixCore s b) (ne : s.a 15%3 ≠ s.a 30%3)
    (v : Valid s b P) : Vacant s b P :=
  fun i a => no_extras cl h.2.2.2.1 (v i a).1 (split_width h ne (v i a).1)

theorem split_mixed (s : Family) (cl : Clean s) (b : Int) (h : SixCore s b)
    (ne : s.a 15%3 ≠ s.a 30%3) (diff : s.a 15%5 ≠ s.a 30%5) : ¬Covers s := by
  intro cov
  obtain ⟨r,z⟩ := core_digits h
  obtain ⟨x,y,a,d,e⟩ := two_live (split_width h ne r)
  obtain ⟨c,g,l⟩ : ∃ c, Survives s b (s.a 15) c ∧ c%5 ≠ s.a 30%5 := by
    by_cases u : x%5 = s.a 30%5
    · exact ⟨y,d,by omega⟩
    exact ⟨x,a,u⟩
  have nr : ¬Slot s b (s.a 15) 6 5 := fun k => ne (k.2.2 (by decide)).symm
  have nz : ¬Slot s b (s.a 30) 3 5 := fun k => ne (k.2.2 (by decide))
  have k := g.2.2.2.1 (core15 h)
  have p := h.2.2.2.2.1.2.2.2
  have q := h.2.2.2.2.2.1.2.2.2
  have v : Valid s b (board (s.a 15) (s.a 30) c (s.a 30) (s.a 15)) := by
    intro i m
    simp only [board,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact g
    · exact ⟨z,g.2.1,g.2.2.1,fun f => (nz f).elim,fun _ => l⟩
    · exact ⟨r,q.1,q.2,fun _ => Ne.symm diff,fun f => (nr f).elim⟩
    exact ⟨z,p.1,p.2,fun f => (nz f).elim,fun _ => diff⟩
  obtain ⟨col,dist⟩ := layout (m := true) ne l k (fun _ => Ne.symm diff)
  exact mixed_impossible cov cl h.2.2.1 h.2.2.2.1 v (split_empty cl h ne v) col dist

end NDCSGeneral.Q3.Grid
