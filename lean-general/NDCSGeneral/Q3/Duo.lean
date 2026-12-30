import NDCSGeneral.Q3.LaterFour

namespace NDCSGeneral.Q3.DP
open Three Sieve

variable {a b q : Nat} {U : Slots} {t : Bool}

theorem duo_eq {X : List Nat} (hi : ∀ r ∈ X, 4096 < r) (v : Nat → Nat) (S : List Nat) :
    den duo X = den sched X ∧ envelope duo v X S = envelope sched v X S := by
  induction X generalizing S with
  | nil => exact ⟨rfl,rfl⟩
  | cons p X ih =>
    have e : duo p = sched p := if_neg (Nat.not_le_of_gt (hi p (by simp)))
    specialize ih (fun r m => hi r (List.mem_cons_of_mem _ m))
    rw [den,den,envelope,envelope,e,(ih S).1,(ih S).2,(ih (p::S)).2]
    exact ⟨rfl,rfl⟩

def rate4 := up (scale4*rate 0) weight

theorem duo_limit (n : Nat) : Limit duo (strip 262144 n) scale4 rate4 := by
  have h : Limit sched (strip 262144 n) scale4 rate4 :=
    rescale (tail_limit n) (by decide +kernel) (by decide +kernel)
  intro v c cap S
  obtain ⟨d,e⟩ := duo_eq (X := strip 262144 n)
    (fun r m => Nat.lt_trans (by decide) (strip_mem.mp m).1) v S
  rw [d,e]
  exact h v c cap S

def residue4 := up (rate4*3^3*s64.cube) scale4

theorem duo_margin (t : Bool) : tariff t+(z64-z1)+residue4 < scale4 := by
  cases t <;> decide +kernel

theorem required_exact (h : Required U t a b q) (N : Nat) :
    envelope duo (copies [1,3,6] U) (primes 5 N) [] < den duo (primes 5 N) := by
  obtain ⟨pre,st⟩ := duo_prefix h
  have tail := with_tail st (duo_limit N) (by decide +kernel) (copies_max U)
  rw [den_reverse] at tail
  have full := collect_stage (z := residue4) pre tail
  rw [←primes_strip,Nat.add_comm 262144,primes_strip] at full
  have pos := den_pos (duo_valid (leaf_primes (N+262144)))
  rw [primes_strip] at pos
  have strict := Nat.lt_of_le_of_lt full (Nat.mul_lt_mul_of_pos_left (duo_margin t) pos)
  rw [Nat.mul_comm _ scale4] at strict
  have small := Nat.lt_of_mul_lt_mul_left strict
  rw [den_append] at small
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt
    (pad_lower duo _ (primes 5 N) (strip N 262144) []) small)

theorem required_charge (h : Required U t a b q) (ho : ∀ k n, U k n → Ordinary n) (N : Nat) :
    charge [1,3,6] N duo U < den duo (primes 5 N) :=
  Nat.lt_of_le_of_lt (charge_envelope ho duo) (required_exact h N)

end NDCSGeneral.Q3.DP

namespace NDCSGeneral.Q3.Three
open DP Sieve

variable {U : Slots} {a b q N : Nat}

def Forced (U : Slots) (a : Nat) := Leaf a ∧ ∀ n, triple U n → a ∣ n

theorem three_forced (ha : Forced U a) (hb : Forced U b) (hq : Forced U q)
    (ab : a ≠ b) (aq : a ≠ q) (bq : b ≠ q) (N : Nat) :
    envelope duo (copies [1,3,6] U) (primes 5 N) [] < den duo (primes 5 N) := by
  have top {x y z : Nat} (hx : Forced U x) (hy : Forced U y) (hz : Forced U z)
      (xy : x ≠ y) (xz : x < z) (yz : y < z) : Required U true x y z :=
    ⟨hx.1,hz.1,xz,hx.2,hz.2,fun _ => ⟨hy.1,xy,yz,hy.2⟩,by simp⟩
  by_cases h : a < q ∧ b < q
  · exact required_exact (top ha hb hq ab h.1 h.2) N
  by_cases k : a < b
  · exact required_exact (top ha hq hb aq k (by omega)) N
  exact required_exact (top hb hq ha bq (by omega) (by omega)) N

theorem unique_repeat (ho : ∀ k n, U k n → Ordinary n)
    (low : den duo (primes 5 N) ≤ charge [1,3,6] N duo U)
    (must : ∀ r n, Leaf r → repeated U r → triple U n → r ∣ n)
    (ha : Leaf a) (ra : repeated U a) (hq : Leaf q) (rq : repeated U q) : a = q := by
  have f (x : Nat) (h : Leaf x) (r : repeated U x) : Forced U x := ⟨h,fun n => must x n h r⟩
  by_cases more : ∃ b, Leaf b ∧ repeated U b ∧ b ≠ a ∧ b ≠ q
  · obtain ⟨b,hb,rb,ba,bq⟩ := more
    apply Classical.byContradiction
    intro aq
    exact Nat.not_le_of_gt (three_forced (f a ha ra) (f b hb rb) (f q hq rq)
      (Ne.symm ba) aq bq N) (Nat.le_trans low (charge_envelope ho duo))
  have only (r : Nat) (h : Leaf r) (m : repeated U r) : r = a ∨ r = q :=
    Classical.byContradiction fun e => more ⟨r,h,m,fun x => e (.inl x),fun x => e (.inr x)⟩
  rcases Nat.lt_trichotomy a q with lt|eq|gt
  · have h : Required U false a a q := ⟨ha,hq,lt,(f a ha ra).2,(f q hq rq).2,
      by simp,fun _ => only⟩
    exact False.elim (Nat.not_le_of_gt (required_charge h ho N) low)
  · exact eq
  have h : Required U false q q a := ⟨hq,ha,gt,(f q hq rq).2,(f a ha ra).2,
    by simp,fun _ r l m => (only r l m).symm⟩
  exact False.elim (Nat.not_le_of_gt (required_charge h ho N) low)

end NDCSGeneral.Q3.Three
