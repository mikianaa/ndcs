import NDCSGeneral.Q3.LongTail

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells Tail
variable {s : Family} {b z c d e : Int} {N : Nat} {D : Trials} {high : Bool}

theorem row_low (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (w : width s b z = 3) (lim : Bound s N) (v : valid plan (primes 7 N)) :
    3*den plan (primes 7 N) ≤ bill plan (billRow s b z) (primes 7 N) [] := by
  change (survivors s b z).length = 3 at w
  obtain ⟨c,d,e,eq⟩ : ∃ c d e, survivors s b z = [c,d,e] := by
    generalize survivors s b z = L at *
    cases L with
    | nil => simp at w
    | cons c L =>
      cases L with
      | nil => simp at w
      | cons d L =>
        cases L with
        | nil => simp at w
        | cons e L => simp at w; exact ⟨c,d,e,by simp [w]⟩
  obtain ⟨nd,u⟩ := surv_mem eq
  obtain ⟨ec,hc⟩ := u c (by simp)
  obtain ⟨ed,hd⟩ := u d (by simp)
  obtain ⟨ee,he⟩ := u e (by simp)
  simp at nd
  have low (i) (hi : Survives s b z i) : den plan (primes 7 N) ≤
      bill plan (fun p S => 2*capacity (profile s b z i) S p-plan p) (primes 7 N) [] := by
    rw [←as_bill]
    apply Nat.le_trans (cell_charge cov cl hb h lim hi v)
    apply Nat.le_trans (m := envelope plan (copies cellTags (CellUse s b z i)) (primes 7 N) [])
    · apply price_envelope plan _ (by simp) (primes_nodup _ _)
      · rintro ⟨j,n⟩ hy hu
        have ho : Outside n := hu.1
        exact ⟨hu,ho.1.2.1,fun _ hp hd => .inr (row5_support (entries_mem.mp hy).2 ho hp hd)⟩
      simpa using (show ∀ p ∈ primes 7 N, Atom p from fun _ m => (primes_mem.mp m).2.2)
    exact (envelope_order (single_use s b z i) (fun _ _ => rfl) []).2
  have l := Nat.add_le_add (Nat.add_le_add (low _ hc) (low _ hd)) (low _ he)
  rw [←bill_add,←bill_add] at l
  apply Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by omega)) l)
  apply bill_mono
  intro p _ S _
  have g := col_cap s b z (show c%5 ≠ d%5 by rw [ec,ed]; grind)
    (show c%5 ≠ e%5 by rw [ec,ee]; grind) (show d%5 ≠ e%5 by rw [ed,ee]; grind) p S
  have a (i : Int) : capacity (profile s b z i) S p =
      2^S.length + capacity (more s b z) S p + capacity (col s b z i) S p := by
    unfold profile
    rw [cap_add (fun n => 1+more s b z n) (col s b z i),
      cap_add (fun _ => 1) (more s b z),constant_cap,Nat.mul_one]
  simp only [billRow,a]; omega

theorem restricted_excluded (run : scan route seed = meter128) (cov : Covers s)
    (cl : Clean s) (hb : Parity s b) (h : AtFive s b) (w : width s b z = 3)
    (r : Restricted s b z high D) : False := by
  obtain ⟨N,lim⟩ := s.finite
  have v : valid plan full := valid_plan _ _
  have a := prefix_sum r run
  have positive := den_pos v
  have e := gap_algebra (B := 0) (L := 0) (R := rate 0*232) a
    (by simp) (growth_full run) positive margin
  have t := row_tail s b z v (limit_plan N) []
  simp only [List.length_nil,Nat.pow_zero,Nat.one_pow,Nat.mul_one] at t
  have pos := den_pos (valid_plan 262144 N)
  have x := Nat.lt_of_le_of_lt t (Nat.mul_lt_mul_of_pos_right e pos)
  let K := 5+(262139+N)
  have hv : valid plan (primes 7 K) := by unfold K; rw [strip_grid]; exact valid_plan _ _
  have l := row_low cov cl hb h w (N := K) (fun n m => Nat.le_trans (lim n m) (by unfold K; omega)) hv
  have eq : primes 7 K = full++strip 262144 N := by unfold K; rw [strip_grid,strip_add]; rfl
  rw [eq,den_append] at l
  rw [Nat.mul_assoc weight (3*den plan full),Nat.mul_assoc 3] at x
  exact Nat.not_le_of_gt x (Nat.mul_le_mul_left _ l)

def Triple (s : Family) (b z : Int) :=
  ∃ a c d, [a,c,d].Nodup ∧ Point s b z a ∧ Point s b z c ∧ Point s b z d

theorem three_points (run : scan route seed = meter128) (cov : Covers s) (cl : Clean s)
    (hb : Parity s b) (h : AtFive s b) (w : width s b z = 3) : Triple s b z := by
  have pay := checked_cells cov cl hb h
  have uniq : ¬(∀ a c, Point s b z a → Point s b z c → a=c) := by
    intro same
    have hi : ¬Short s b z 4 := fun u =>
      short_cases (prove_rank (by decide) price_rank2) (prove_rank (by decide) price_rank3)
        (prove_rank (by decide) price_rank4) cl pay ⟨w,singleton_excluded cl pay w,u,same⟩
    obtain ⟨q,one⟩ : ∃ q, ∀ p, Point s b z p → p=q := by
      by_cases l : ∃ q, Point s b z q
      · obtain ⟨q,u⟩ := l
        exact ⟨q,fun p e => same p q e u⟩
      exact ⟨0,fun p e => (l ⟨p,e⟩).elim⟩
    exact restricted_excluded run cov cl hb h w (D := [q]) (high := true)
      ⟨fun p e => List.mem_singleton.mpr (one p e),rfl,fun _ => hi,by simp⟩
  apply Classical.byContradiction
  intro no
  apply uniq
  intro a c ha hc
  apply Classical.byContradiction
  intro ac
  have all (p) (e : Point s b z p) : p ∈ [a,c] := by
    apply Classical.byContradiction
    intro o
    simp at o
    exact no ⟨p,a,c,by simp [o,ac],e,ha,hc⟩
  have r : Restricted s b z false [a,c] := by
    refine ⟨all,rfl,by simp,fun _ => ⟨by simp [ac],by simp [ha.1.1,hc.1.1],?_⟩⟩
    intro n e p m
    simp at m
    rcases m with rfl|rfl
    · exact point_rule cl ha e
    exact point_rule cl hc e
  exact restricted_excluded run cov cl hb h w r

end NDCSGeneral.Q3.Wide
