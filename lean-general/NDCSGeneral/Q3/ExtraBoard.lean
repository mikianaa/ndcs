import NDCSGeneral.Q3.ExtraCell
import NDCSGeneral.Q3.GridRooms
import NDCSGeneral.Q3.GridSplit
import NDCSGeneral.Q3.LongJoin

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells
variable {s : Family} {b : Int} {M : Nat} {F G : Choice}

def Low (r : Nat) (f : Nat → Nat) (m charge : Nat) :=
  weight*(r*den plan (span m)) ≤
    weight*thin plan (rowScore r plan f) (span m) 0 1 + den plan (span m)*charge

theorem long_low (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) {i : Cell} (sur : Survives s b i.row i.col)
    (wide : width s b i.row = 3) (e : Vec → Nat)
    (hx : ∀ n, e (F n) ≤ 5) (hy : ∀ n, e (G n) ≤ 5)
    (pd : ∀ n, plain s b i n ≤ midway F G e n) :
    Low (7-avg (e (F 7)) (e (G 7))) (midway F G e) M rent := by
  let r := 7-avg (e (F 7)) (e (G 7))
  let f := midway F G e
  let w := more s b i.row
  have zero : w 7 = 0 := if_neg fun l =>
    singleton_excluded cl (checked_cells cov cl hb h) wide (short_one.mpr ⟨7,leaf_seven,l⟩)
  have bd (n) : f n ≤ 5 := by
    have := hx n; have := hy n; unfold f midway avg; omega
  have cap (n) : copies cellTags (CellUse s b i.row i.col) n ≤ f n+w n := by
    apply Nat.le_trans (single_use ..)
    have t : plain s b i n ≤ f n := pd n
    unfold plain at t; unfold profile w; omega
  have a := cap 7
  rw [zero] at a
  have l : r + f 7 = 7 := by
    change 7-f 7+f 7=7
    have := bd 7; omega
  have d : rowDemand r (fun n => f n+w n) M := by
    have := bd 7
    apply retained_cell cov cl hb h sur lim cap <;> omega
  have k := d (262137+M) (by omega) plan (valid_plan _ _)
  rw [show envelope plan (fun n => f n+w n) _ [7] = _ from bundle_price _ plan _ []] at k
  have t : HasMarks w := marks cl (Wide.three_points Wide.long_scan cov cl hb h wide)
  have p := fee_extra t (fun n => bit_le _) bd (show r ≤ 7 by omega) M
  have u : CostAt r f M ≤ thin plan (rowScore r plan f) (span M) 0 1 := by
    unfold rowScore CostAt
    rw [thin_linear,Nat.one_mul]
    exact Nat.add_le_add (thin_initial ..) (Nat.mul_le_mul_left _ (thin_initial ..))
  exact Nat.le_trans (Nat.mul_le_mul_left weight k)
    (Nat.le_trans p (Nat.add_le_add (Nat.mul_le_mul_left weight u) (Nat.le_refl _)))

theorem low_sum {R : Vec}
    (a : Low R.a (midway F G Vec.a) M 0) (b' : Low R.b (midway F G Vec.b) M rent)
    (c : Low R.c (midway F G Vec.c) M rent) (d : Low R.d (midway F G Vec.d) M rent) (W : Vec) :
    weight*(total R W*den plan (span M)) ≤
      weight*thin plan (pairScore R W F G) (span M) 0 1 + den plan (span M)*reserve W := by
  have plus (A B : Score) : thin plan (fun p j u => A p j u+B p j u) (span M) 0 1 =
      thin plan A (span M) 0 1 + thin plan B (span M) 0 1 := by
    simpa only [Nat.one_mul] using thin_linear (τ := plan) A B 1 1 (span M) 0 1
  unfold pairScore
  rw [plus,plus,thin_linear]
  have scale (z : Nat) (A : Score) :
      thin plan (fun p j u => z*A p j u) (span M) 0 1 = z*thin plan A (span M) 0 1 := by
    simpa only [Nat.zero_mul,Nat.add_zero] using thin_linear (τ := plan) A A z 0 (span M) 0 1
  rw [scale,scale]
  have k := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left W.a a)
    (Nat.mul_le_mul_left W.b b')) (Nat.mul_le_mul_left W.c c)) (Nat.mul_le_mul_left W.d d)
  simp only [total,reserve,Nat.add_mul,Nat.mul_add,Nat.mul_zero,Nat.add_zero] at k ⊢
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

theorem wide_board (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    {P : Board} (v : Valid s b P) (col : Columns true P) (d : Distinct P)
    (off : ∀ u, more s b P.a.row u = 0)
    (wb : width s b P.b.row = 3) (wc : width s b P.c.row = 3) (wd : width s b P.d.row = 3) :
    False := by
  obtain ⟨F,G,hf,hg,p⟩ := pad s b col d
  obtain ⟨N,lim⟩ := s.finite
  let R := remain (F 7) (G 7)
  have x := cell_demand cov cl hb h lim (v P.a (by simp)) off Vec.a (option_bound (hf 7)).1
    (option_bound (hg 7)).1 (fun n => (p n).1)
  have low : Low R.a (midway F G Vec.a) N 0 := by
    rw [Low,Nat.mul_zero,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (single_thin x (n := 262137+N) (by omega) (valid_plan _ _))
  have l := long_low cov cl hb h lim (v P.b (by simp)) wb Vec.b (fun n => (option_bound (hf n)).2.1)
    (fun n => (option_bound (hg n)).2.1) (fun n => (p n).2.1)
  have y := long_low cov cl hb h lim (v P.c (by simp)) wc Vec.c (fun n => (option_bound (hf n)).2.2.1)
    (fun n => (option_bound (hg n)).2.2.1) (fun n => (p n).2.2.1)
  have z := long_low cov cl hb h lim (v P.d (by simp)) wd Vec.d (fun n => (option_bound (hf n)).2.2.2)
    (fun n => (option_bound (hg n)).2.2.2) (fun n => (p n).2.2.2)
  obtain ⟨w,upper⟩ := room_prices (hf 7) (hg 7)
  have u := upper F hf N
  have t := upper G hg N
  have ll := low_sum (R := R) low l y z w
  have k := Nat.mul_le_mul_left weight (midway_offer R w F G (span N))
  rw [Nat.mul_left_comm weight 2,Nat.mul_add] at k
  unfold R span at k ll
  omega

end NDCSGeneral.Q3.Grid
