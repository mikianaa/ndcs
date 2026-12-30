import NDCSGeneral.Q3.Required

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {P D L : List Nat} {W a b q p m r : Nat} {s : Trio} {U : Slots} {t : Bool}

theorem joint_dot (g : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → W*joint P D j ≤ den duo P*read L j) :
    W*mass duo P (fun S => if S.length < n then gate D g S else 0) ≤ den duo P*dot g L n := by
  induction n with
  | zero => simp [zero_mass,dot]
  | succ n ih =>
    have e : (fun S : List Nat => if S.length < n+1 then gate D g S else 0) =
        fun S => (if S.length < n then gate D g S else 0) +
          g n * gate D (fun i => if i=n then 1 else 0) S := by
      funext S
      by_cases a : D ⊆ S
      · rcases Nat.lt_trichotomy S.length n with h|h|h
        · simp [gate,a,h,Nat.ne_of_lt h,show S.length < n+1 by omega]
        · simp [gate,h,a]
        simp [gate,a,show ¬ S.length < n+1 by omega,show ¬ S.length < n by omega,Nat.ne_of_gt h]
      simp [gate,a]
    rw [e,plus,scale,dot,Nat.mul_add,Nat.mul_add]
    refine Nat.add_le_add (ih fun j hj => h _ (by omega)) ?_
    rw [Nat.mul_left_comm W,Nat.mul_left_comm (den duo P)]
    exact Nat.mul_le_mul_left _ (h n (by omega))

noncomputable def hinge (U : Slots) (p : Nat) (S : List Nat) := 2*capacity (copies [1,3,6] U) S p-duo p

theorem quote_bound (hp : Leaf p) (h : Tracks P W s)
    (cap : ∀ S, S.Sublist P → capAt U p S m r D)
    (vec : ∀ j, j ≤ lastBin → W*joint P D j ≤ den duo P*read L j) :
    W*mass duo P (hinge U p) ≤ den duo P*(2*p-duo p)*quote s p m r L := by
  let f := fun j => if j ≤ lastBin then flat p m j else 2*3*2^j
  have e : mass duo P (hinge U p) ≤ mass duo P (fun S => f S.length +
      (if S.length < lastBin+1 then gate D (liftFee p m r) S else 0)) := by
    apply mono
    intro S hs
    have c := cap S hs
    simp only [capAt,gate] at c
    by_cases b : S.length ≤ lastBin
    · simp only [f,if_pos b,if_pos (show S.length < lastBin+1 by omega),
        hinge,gate,liftFee,flat]
      split <;> split at c <;> first | contradiction | omega
    have z := capacity_limit (copies_max U) S p
    simp only [f,if_neg b,hinge]
    omega
  have hd : 0 < 2*p-duo p := Nat.lt_of_lt_of_le (by decide) (duo_floor hp).1
  have hf := fee_bound (c := 3) h.all f (by intro j hj; simp [f,Nat.not_le_of_gt hj]) hd
  have fg (n : Nat) (hn : n ≤ lastBin+1) : dot f s.all.law n = dot (flat p m) s.all.law n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [dot,dot,ih (by omega),show f n = _ from if_pos (by omega : n ≤ lastBin)]
  unfold fee at hf
  rw [fg _ (Nat.le_refl _)] at hf
  rw [plus] at e
  apply Nat.le_trans (Nat.mul_le_mul_left W e)
  rw [Nat.mul_add,quote,Nat.mul_add (den duo P * _)]
  refine Nat.add_le_add hf ?_
  apply Nat.le_trans (joint_dot (L := L) _ _ (fun j hj => vec j (by omega)))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (ceiling _ _ hd)

def actual (t : Bool) (a q p : Nat) (s : Trio) :=
  if p=q then upperFee t p s else if p=a then lowerFee t p s else ordinaryFee t p s

theorem actual_bound (req : Required U t a b q) (hp : Leaf p) (h : Tracks P W s)
    (fr : Front P) (ord : ∀ r ∈ P, r < p) :
    W*mass duo P (hinge U p) ≤ den duo P*(2*p-duo p)*actual t a q p s := by
  have c (S : List Nat) (hs : S.Sublist P) := required_fit req hp (hs.nodup fr.1)
    (fun r m => fr.2.1 r (hs.subset m)) (fun r m => ord r (hs.subset m))
  have two {b : Nat} (hab : a ≠ b) (j : Nat) (hj : j ≤ lastBin) :=
    Nat.le_trans (Nat.mul_le_mul_left W (pair_best fr hab j)) (h.two.2 j hj)
  have one (j : Nat) (hj : j ≤ lastBin) :=
    Nat.le_trans (Nat.mul_le_mul_left W (single_best fr a j)) (h.one.2 j hj)
  cases t with
  | false =>
    have aq := Nat.ne_of_lt req.aq
    by_cases e : p=q
    · exact quote_bound hp h (by simpa [fitsAt,e] using c) one (m := 0) (r := 2) |>
        fun z => by simpa [actual,e,upperFee] using z
    by_cases f : p=a
    · simp only [actual,if_neg e,if_pos f,lowerFee,Bool.false_eq_true,if_false]
      exact quote_bound hp h (by simpa [fitsAt,e,f,Nat.ne_of_lt req.aq] using c) (two aq)
    simp only [actual,if_neg e,if_neg f,ordinaryFee,Bool.false_eq_true,if_false]
    exact quote_bound hp h (by simpa [fitsAt,e,f,Nat.ne_of_lt req.aq] using c) (two aq)
  | true =>
    have ab := (req.middle rfl).2.1
    by_cases e : p=q
    · simp only [actual,if_pos e,upperFee,if_true]
      exact quote_bound hp h (by simpa [fitsAt,e] using c) (two ab)
    have g : actual true a q p s = quote s p 0 8 s.two := by
      simp [actual,e,lowerFee,ordinaryFee]
    rw [g]
    apply quote_bound hp h _ (two ab)
    simpa [fitsAt,e] using c

end NDCSGeneral.Q3.DP
