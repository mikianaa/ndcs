import NDCSGeneral.Q3.RowTariff

namespace NDCSGeneral.Q3.Twelve
open Sieve DP Three Forward Nine Ten Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {s : Family} {b z r : Int} {X S : Trials} {w τ : Nat → Nat}

theorem cap_floor (h : ∀ i, 1 ≤ w i) (S : Trials) (i : Nat) : 2^S.length ≤ capacity w S i := by
  induction S generalizing i with
  | nil => simpa [capacity] using h i
  | cons p S ih =>
    rw [capacity,List.length_cons,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih i) (ih _)

theorem shared_cost {a d : Nat → Nat} (h : ∀ i, 1 ≤ w i)
    (x : ∀ i, a i ≤ 4) (y : ∀ i, d i ≤ 4) (both : ∀ i, a i + d i ≤ 6) (X S : Trials) :
    envelope τ (fun i => 1+a i) X S + envelope τ (fun i => w i+d i) X S ≤
    envelope τ (fun _ => 3) X S + envelope τ (fun i => w i+4) X S := by
  induction X generalizing S with
  | nil => simp [envelope]
  | cons p X ih =>
    have u := capacity_limit x S p
    have v := capacity_limit y S p
    have j := capacity_limit (w := fun i => a i+d i) both S p
    rw [cap_add] at j
    have g := cap_floor h S p
    have k : (2*capacity (fun i => 1+a i) S p - τ p) + (2*capacity (fun i => w i+d i) S p - τ p) ≤
        (2*capacity (fun _ => 3) S p - τ p) + (2*capacity (fun i => w i+4) S p - τ p) := by
      rw [cap_add (fun _ => 1) a,cap_add w d,cap_add w (fun _ => 4),
        constant_cap,constant_cap,constant_cap]
      omega
    have f := Nat.mul_le_mul_right (den τ X) k
    rw [Nat.add_mul,Nat.add_mul _ _ (den τ X)] at f
    have t := Nat.mul_le_mul_left (2*p-τ p-2) (ih S)
    rw [Nat.mul_add,Nat.mul_add (2*p-τ p-2)] at t
    have := ih (p::S)
    rw [envelope,envelope,envelope,envelope]
    omega

theorem row_bill (n : Nat) (h : Scarce w 3) :
    let X := earlyPrimes ++ tailList n
    1000 * (3*envelope trial (fun _ => 1) X [] + envelope trial (fun _ => 3) X [] +
      5*envelope trial w X [] + envelope trial (fun i => w i+4) X []) ≤ 9289 * den trial X := by
  have price {v : Nat → Nat} {c : Nat} {flag : Bool} (cap : ∀ i, v i ≤ c)
      (sc : flag → Scarce v c) (l : c ≤ 7) :=
    quoted (S := []) (L := earlyPrimes) n flag cap sc (by simp) (fun _ m => m) (by decide) l
  have x := price (flag := false) (v := fun _ => 1) (fun _ => Nat.le_refl _) (by simp) (by decide)
  have y := price (flag := false) (v := fun _ => 3) (fun _ => Nat.le_refl _) (by simp) (by decide)
  have a := price (flag := true) h.wide (fun _ => h) (by decide)
  have d := price (flag := true) (plus_four h).wide (fun _ => plus_four h) (by decide)
  obtain ⟨e,f,g,k⟩ := checked
  simp only [List.length_nil,e,f,g,k,show 3+4=7 by decide] at x y a d
  dsimp only
  omega

theorem seven (s : Family) (b : Int) (loc : LocalData s b) (pair : Pair s b 7)
    (data : SevenData s b) (bar : SevenBarrier s b) : ¬Covers s := by
  intro cov
  obtain ⟨r,hr,six⟩ := loc.six
  have ne : s.a 21%3 ≠ r%3 := six.excludes loc.clean pair.1 (.inr rfl) pair.2.1
  have g : Good s b r := ⟨loc.parity,hr,fun h => loc.no6 h.1 (h.2.1 (by decide))⟩
  have pivot : mass4 s b r 7 ≤ 1 := by
    have a : ¬Tagged s b r 1 7 := fun t => loc.no2p _ pair.1 t.2.2.1.1 (t.2.2.1.2.1 (by decide))
    have d : ¬Tagged s b r 2 7 := fun t =>
      t.2.elim (fun h => ne (h.2.2 (by decide))) (fun h => ne (data.2.1.trans (h.2.2 (by decide))))
    have e : ¬Tagged s b r 3 7 := fun t => d (tagC_sub t)
    by_cases t : Tagged s b r 0 7 <;> simp [mass4,copies,count,t,a,d,e]
  obtain ⟨n,h⟩ := s.finite
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (h i m) (by omega)
  have v := (peel_legal n).2
  have z := pair_through loc.clean pair
  have u := peel (lo := fun _ => 1) (hi := fun i => 1+mass4 s b (s.a 21) (i*7)) (k := 4)
    cov (pair_good loc pair) lim (peel_order n) v pair.1 (by decide)
    (show mass4 s b (s.a 21) 7 + 4 ≤ 7 by have := data.2.2.1; omega)
    z (fun i m => Nat.add_le_add (z i m) (Nat.le_refl _))
  have off (i : Nat) (m : ¬7 ∣ i) : mass4 s b r i ≤ other s b r i := by simp [other,m]; omega
  have t := peel (lo := other s b r) (hi := fun i => other s b r i + mass4 s b r (i*7)) (k := 6)
    cov g lim (peel_order n) v pair.1 (by decide) (by omega)
    off (fun i m => Nat.add_le_add (off i m) (Nat.le_refl _))
  have j := shared_cost (τ := trial) (other_floor s b r)
    (fun i => four s b (s.a 21) (i*7)) (fun i => four s b r (i*7))
    (fun i => tags_joint s b ne (i*7)) (earlyPrimes ++ tailList n) []
  have bill := row_bill n (other_upper loc pair bar six)
  have pos := den_pos v
  omega

end NDCSGeneral.Q3.Twelve
