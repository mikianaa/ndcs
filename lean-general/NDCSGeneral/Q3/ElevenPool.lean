import NDCSGeneral.Q3.ExactSeven

namespace NDCSGeneral.Q3.Pure
open DP Sieve Grid Three Twenty

def clash (s : Family) (b : Int) (i : Cell) (a t : Nat) :=
  ∃ j : Label, full s b i.row i.col j ∧ (j.2 = 11 ∨ j.2 = 77 ∧ digits s j 7 = a) ∧
    digits s j 11 = t

def Losses (s : Family) (b : Int) (P : Board) :=
  ∃ i ∈ [P.a,P.b,P.c,P.d], ∃ a : Nat, a < 7 ∧
    (∀ j, CellUse s b i.row i.col j 7 → digits s (j,7) 7 ≠ a) ∧
    4 ≤ Sieve.count (List.range 11) (clash s b i a)

variable {s : Family} {b : Int} {P : Board} {i : Cell} {N M r : Nat} {w : Nat → Nat}

theorem eight_grid (hi : i ∈ [P.a,P.b,P.c,P.d]) (no : ¬Losses s b P)
    (loss : sizeAt s b i 7 + r ≤ 7) (N : Nat) :
    ∃ A B, Kept (full s b i.row i.col) (digits s) (entries cellTags N) r 8 0 A B := by
  obtain ⟨A,nd,len,ha⟩ := choose_digits cellTags (fun j => CellUse s b i.row i.col j 7)
    (fun j => digits s (j,7) 7) loss
  have pick (a) (h : a ∈ A) : ∃ D : List Nat, D.Nodup ∧ D.length = 8 ∧
      ∀ t ∈ D, t < 11 ∧ ¬clash s b i a t := by
    have small : Sieve.count (List.range 11) (clash s b i a) + 8 ≤ 11 := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨i,hi,a,(ha a h).1,fun j g => (ha a h).2 j g.2.1 g,by omega⟩
    obtain ⟨D,dn,dl,f⟩ := choose_digits _ _ id small
    exact ⟨D,dn,dl,fun t ht => ⟨(f t ht).1,fun e =>
      (f t ht).2 t (List.mem_range.mpr (f t ht).1) e rfl⟩⟩
  let B := fun a => if h : a ∈ A then Classical.choose (pick a h) else []
  have spec (a) (h : a ∈ A) : (B a).Nodup ∧ (B a).length = 8 ∧
      ∀ t ∈ B a, t < 11 ∧ ¬clash s b i a t := by
    simpa only [B,dif_pos h] using Classical.choose_spec (pick a h)
  refine ⟨A,B,nd,len,?_,?_,?_,?_⟩
  · intro a h
    refine ⟨(ha a h).1,?_⟩
    rintro ⟨j,u⟩ _ g e
    change u = 7 at e; subst u
    exact (ha a h).2 j g.2.1 g
  · intro a h
    exact ⟨(spec a h).1,by rw [(spec a h).2.1]; decide,by rw [(spec a h).2.1]; decide⟩
  · intro a h t ht
    have f := (spec a h).2.2 t ht
    exact ⟨f.1,fun j _ g u e => f.2 ⟨j,g,u,e⟩⟩
  rw [Nat.add_zero,←len,←tally_const]
  exact tally_eq fun a h => (spec a h).2.1

def eight (r : Nat) (w : Nat → Nat) (p j u : Nat) :=
  Pure.bill r 8 0 (Grid.scaleAt p j) (w u) (w (u*7)) (w (u*11)) (w (u*77))

theorem eight_lower (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (sur : Survives s b i.row i.col) (hi : i ∈ [P.a,P.b,P.c,P.d]) (no : ¬Losses s b P)
    (cap : ∀ n, sizeAt s b i n ≤ w n) (hr : 2 ≤ r)
    (loss : sizeAt s b i 7 + r ≤ 7) {n : Nat} (lim : Bound s (11+n)) :
    (r*8)*den plan (strip 11 n) ≤ thin plan (eight r w) (strip 11 n) 0 1 := by
  obtain ⟨A,B,g⟩ := eight_grid hi no loss (11+n)
  have ok : legal (tenths plan) (strip 11 n) := by
    intro p m
    have := valid_plan 11 n p m
    unfold tenths; omega
  have k := variants_grid (V := CellUse s b i.row i.col) hr (by decide : 0 < 8) g
    (board_grid cov cl hb h lim sur) (fun _ _ f => f.1) cap ok
  have e : score r 8 0 (tenths plan) w = fun p j u => 5*eight r w p j u := by
    funext p j u
    have q (x : Nat) : 10*(2^j*x)-tenths plan p = 5*Grid.scaleAt p j x := by
      unfold tenths Grid.scaleAt Grid.hinge
      rw [Nat.mul_sub,Nat.mul_assoc 2]; omega
    simp only [score,eight,Pure.bill,pool,q]
    grind
  rw [e,five_thin,five_den,Nat.mul_left_comm] at k
  exact Nat.le_of_mul_le_mul_left k (Nat.pow_pos (by decide))

theorem eight_step (r : Nat) (w : Nat → Nat) (p j n : Nat) :
    2*eight r w p j n ≤
      rowScore r plan w p (j+1) (n*11) + rowScore r plan w p (j+1) n +
      14*rowScore r plan w p j n := by
  have join (x y : Nat) : 2*Grid.scaleAt p j (x+y) ≤
      Grid.scaleAt p (j+1) x + Grid.scaleAt p (j+1) y := by
    unfold Grid.scaleAt Grid.hinge
    rw [Nat.mul_add,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm _ 2 x,
      Nat.mul_right_comm _ 2 y]
    omega
  have x := join (bundle w n) (bundle w (n*11))
  unfold bundle at x
  rw [show n*11*7=n*77 by rw [Nat.mul_assoc],←Nat.add_assoc] at x
  have y := Nat.mul_le_mul_left (r-1) (join (w n) (w (n*11)))
  rw [Nat.mul_add,Nat.mul_left_comm] at y
  have eq (l u : Nat) : scaled plan w p l u = Grid.scaleAt p l (w u) := by
    simp [scaled,Grid.scaleAt,Grid.hinge,Nat.mul_assoc]
  have eq' (l u : Nat) : scaled plan (bundle w) p l u = Grid.scaleAt p l (bundle w u) := by
    simp [scaled,Grid.scaleAt,Grid.hinge,Nat.mul_assoc]
  simp only [rowScore,eq',eq,Nat.one_mul,bundle,eight,Pure.bill,pool,Nat.sub_zero,
    show 8-1 = 7 by decide,show n*11*7=n*77 by rw [Nat.mul_assoc],
    Nat.mul_comm (r-1) 7,Nat.mul_assoc 7]
  omega

end NDCSGeneral.Q3.Pure
