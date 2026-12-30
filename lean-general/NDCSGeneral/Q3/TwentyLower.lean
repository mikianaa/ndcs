import NDCSGeneral.Q3.TwentyUpper

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid Pure Cells

def tenths (t : Nat → Nat) (p : Nat) := 5*t p

theorem five_den (t : Nat → Nat) (X : Trials) :
    baseDen (tenths t) X = 5^X.length * den t X := by
  induction X with
  | nil => rfl
  | cons p X ih =>
    rw [baseDen,den,ih,List.length_cons,Nat.pow_succ,
      show 10*p-tenths t p = 5*(2*p-t p) by rw [Nat.mul_sub]; unfold tenths; omega]
    ac_rfl

theorem five_thin (t : Nat → Nat) (f : Score) (X : Trials) (j d : Nat) :
    sift (tenths t) (fun p k u => 5*f p k u) X j d = 5^X.length * thin t f X j d := by
  induction X generalizing j d with
  | nil => simp [sift,thin]
  | cons p X ih =>
    rw [sift,thin,ih,ih,ih,five_den,List.length_cons,Nat.pow_succ,
      show 10*p-tenths t p-10 = 5*(2*p-t p-2) by rw [Nat.mul_sub,Nat.mul_sub]; unfold tenths; omega]
    grind

def cellScore (r m v : Nat) (w : Nat → Nat) (p j n : Nat) :=
  Pure.bill r m v (scaleAt p j) (w n) (w (n*7)) (w (n*11)) (w (n*77))

theorem per_cell {r M : Nat} {w : Nat → Nat} (h : Need r w M) {n : Nat} (le : M ≤ 11+n) :
    (r*(11-w 11)-w 77)*den policy (strip 11 n) ≤
      thin policy (cellScore r (11-w 11) (w 77) w) (strip 11 n) 0 1 := by
  have ok : legal (tenths policy) (strip 11 n) := by
    intro p m
    have := valid_policy 11 n p m
    unfold tenths; omega
  have e (m v : Nat) : score r m v (tenths policy) w =
      fun p j u => 5*cellScore r m v w p j u := by
    funext p j u
    have q (x : Nat) : 10*(2^j*x)-tenths policy p = 5*scaleAt p j x := by
      unfold tenths scaleAt Grid.hinge
      rw [Nat.mul_sub,Nat.mul_assoc 2]; omega
    simp only [score,cellScore,Pure.bill,Pure.pool,q]
    grind
  have k := h n le _ ok
  rw [e,five_thin,five_den,Nat.mul_left_comm] at k
  exact Nat.le_of_mul_le_mul_left k (Nat.pow_pos (by decide))

def AllNeed (r : Vec) (F G : Choice) (M : Nat) :=
  Need r.a (midway F G Vec.a) M ∧ Need r.b (midway F G Vec.b) M ∧
  Need r.c (midway F G Vec.c) M ∧ Need r.d (midway F G Vec.d) M

def Possible (r u : Vec) :=
  ∃ F G M, Allowed false F ∧ Allowed false G ∧ allocate F G 11 = u ∧ AllNeed r F G M

variable {r u w : Vec} {F G : Choice} {M : Nat}

theorem lower (h : AllNeed r F G M) (w : Vec) {n : Nat} (le : M ≤ 11+n) :
    target r (allocate F G 11) (allocate F G 77) w * den policy (strip 11 n) ≤
    thin policy (offer20 r (allocate F G 11) (allocate F G 77) w F G) (strip 11 n) 0 1 := by
  have a := Nat.mul_le_mul_left w.a (per_cell h.1 le)
  have b := Nat.mul_le_mul_left w.b (per_cell h.2.1 le)
  have c := Nat.mul_le_mul_left w.c (per_cell h.2.2.1 le)
  have d := Nat.mul_le_mul_left w.d (per_cell h.2.2.2 le)
  have plus (A B : Score) : thin policy (fun p j u => A p j u+B p j u) (strip 11 n) 0 1 =
      thin policy A (strip 11 n) 0 1 + thin policy B (strip 11 n) 0 1 := by
    simpa only [Nat.one_mul] using thin_linear (τ := policy) A B 1 1 (strip 11 n) 0 1
  have scale (z : Nat) (A : Score) :
      thin policy (fun p j u => z*A p j u) (strip 11 n) 0 1 = z*thin policy A (strip 11 n) 0 1 := by
    simpa only [Nat.zero_mul,Nat.add_zero] using thin_linear (τ := policy) A A z 0 (strip 11 n) 0 1
  unfold offer20 whole vs target
  simp only [vs,Nat.add_mul,Nat.mul_assoc]
  rw [plus,plus,thin_linear,scale,scale]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d

theorem excluded {U : List Nat} {K : Curve} {Z : Nat} (ok : test20 r u w U K Z) : ¬Possible r u := by
  rintro ⟨F,G,N,hf,hg,rfl,h⟩
  exact Nat.not_le_of_gt (quoted hf hg ok N) (lower h w (by omega))

theorem all_need {s : Family} {b : Int} {P : Board} (cov : Covers s) (cl : Clean s)
    (hb : Parity s b) (h : AtFive s b) (lim : Bound s M)
    (live : Valid s b P) (empty : Vacant s b P) (hf : Allowed false F) (hg : Allowed false G)
    (pd : Padded s b P F G) : AllNeed (actual s b P) F G M := by
  have cell {i : Cell} (hi : i ∈ [P.a,P.b,P.c,P.d]) (e : Coord) (mem : e ∈ [Vec.a,Vec.b,Vec.c,Vec.d])
      (cap : ∀ n, plain s b i n ≤ midway F G e n) :
      Need (6-Cells.col s b i.row i.col 7) (midway F G e) M := by
    have l : Cells.col s b i.row i.col 7 ≤ 4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _)
    have := bit_le (s.mem 7)
    have := copies_seven (empty i hi) i.col
    apply need_cell (i := i) cov cl hb h (live i hi) lim
    · intro n
      apply Nat.le_trans (single_use ..)
      rw [profile,empty i hi,Nat.add_zero]
      exact cap n
    · intro n
      have k := (tiny e mem (hf n) (hg n)).2
      rw [mid_coord e mem] at k
      exact k
    · omega
    omega
  exact ⟨cell (i := P.a) (by simp) Vec.a (by simp) (fun n => (pd n).1),
    cell (i := P.b) (by simp) Vec.b (by simp) (fun n => (pd n).2.1),
    cell (i := P.c) (by simp) Vec.c (by simp) (fun n => (pd n).2.2.1),
    cell (i := P.d) (by simp) Vec.d (by simp) (fun n => (pd n).2.2.2)⟩

end NDCSGeneral.Q3.Twenty
