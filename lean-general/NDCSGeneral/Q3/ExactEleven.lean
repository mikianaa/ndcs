import NDCSGeneral.Q3.ElevenPool

namespace NDCSGeneral.Q3.Pure
open Grid DP Three Sieve Cells Twenty

theorem move_trial (X : Trials) (A : Score) (j d q : Nat) :
    thin plan (fun p k u => A p (k+1) (u*q)) X j d = thin plan A X (j+1) (d*q) := by
  induction X generalizing j d with
  | nil => rfl
  | cons p X ih =>
    rw [thin,thin,ih,ih,ih,show d*p*q=d*q*p by ac_rfl]

theorem move_count (X : Trials) (A : Score) (j d : Nat) :
    thin plan (fun p k u => A p (k+1) u) X j d = thin plan A X (j+1) d := by
  simpa only [Nat.mul_one] using move_trial X A j d 1

theorem late_eight {r n : Nat} {w : Nat → Nat}
    (h : r*8 * den plan (strip 11 n) ≤ thin plan (eight r w) (strip 11 n) 0 1) :
    LateRow r w (4+n) := by
  let X := strip 11 n
  let A := rowScore r plan w
  have skip (L : Trials) (big : ∀ p ∈ L, 11 < p) (j d : Nat) :
      thin plan (skip11 A) L j d = thin plan A L j d := by
    induction L generalizing j d with
    | nil => rfl
    | cons p L ih =>
      specialize ih (fun q u => big _ (List.mem_cons_of_mem _ u))
      have ne := Nat.ne_of_gt (big p (by simp))
      rw [thin,thin,ih,ih,ih,skip11,if_neg ne]
  have t := thin_mono (τ := plan) (eight_step r w) X 0 1
  have l := thin_linear (τ := plan) (eight r w) (eight r w) 2 0 X 0 1
  have y := thin_linear (τ := plan) (fun p k u => A p (k+1) (u*11))
    (fun p k u => A p (k+1) u) 1 1 X 0 1
  have z := thin_linear (τ := plan) (fun p k u => A p (k+1) (u*11) + A p (k+1) u) A 1 14 X 0 1
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at l y z
  rw [y,move_count,move_trial] at z
  rw [l,z] at t
  have cost := Nat.le_trans (Nat.mul_le_mul_left 2 h) t
  rw [LateRow,past_eleven,den,thin]
  have g := skip X (fun p m => (strip_mem.mp m).1)
  change r*(16*den plan X) ≤ 0*den plan X + thin plan (skip11 A) X (0+1) (1*11) +
    thin plan (skip11 A) X (0+1) 1 + 14*thin plan (skip11 A) X 0 1
  rw [g,g,g,Nat.zero_mul,Nat.zero_add]
  apply Nat.le_trans _ cost
  exact Nat.le_of_eq (by rw [←Nat.mul_assoc,←Nat.mul_assoc,show r*16 = 2*(r*8) by omega])

variable {s : Family} {b : Int} {P : Board} {F G : Choice} {M : Nat}

theorem four_digits (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s M) (v : Valid s b P) (empty : Vacant s b P)
    (hf : Allowed false F) (hg : Allowed false G) (p : Padded s b P F G)
    (m : actual s b P ∈ pending) : Losses s b P := by
  apply Classical.byContradiction
  intro no
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Vec → Nat)
      (pd : ∀ n, plain s b i n ≤ midway F G e n) :
      LateRow (6-Cells.col s b i.row i.col 7) (midway F G e) (262137+M) := by
    have cap (n) : sizeAt s b i n ≤ midway F G e n := by
      apply Nat.le_trans (single_use ..)
      rw [profile,empty i hi,Nat.add_zero]; exact pd _
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have := bit_le (s.mem 7)
    have := copies_seven (empty i hi) i.col
    rw [show 262137+M = 4+(262133+M) by omega]
    apply late_eight
    apply eight_lower cov cl hb h (v i hi) hi no cap (by omega)
    · unfold sizeAt; omega
    exact fun j k => Nat.le_trans (lim j k) (by omega)
  exact pending_blank m F G M hf hg
    ⟨cell (i := P.a) (by simp) Vec.a (fun n => (p n).1),
     cell (i := P.b) (by simp) Vec.b (fun n => (p n).2.1),
     cell (i := P.c) (by simp) Vec.c (fun n => (p n).2.2.1),
     cell (i := P.d) (by simp) Vec.d (fun n => (p n).2.2.2)⟩

end NDCSGeneral.Q3.Pure
