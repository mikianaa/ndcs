import NDCSGeneral.Q3.BandProof
import NDCSGeneral.Q3.ChunkProof

namespace NDCSGeneral.Q3.DP
open Sieve Three

theorem tail_limit (n : Nat) : Limit sched (strip 262144 n) weight (rate 0) :=
  continuation bands_pass n

theorem prefix_total : compute (primes 5 262144) (start weight lastBin) = (z64,s64) :=
  chunks_pass

theorem extend_price {w : Nat → Nat}
    (h : ∀ n, envelope sched w (primes 5 262144 ++ strip 262144 n) [] <
      den sched (primes 5 262144 ++ strip 262144 n)) (N : Nat) :
    envelope sched w (primes 5 N) [] < den sched (primes 5 N) := by
  have a := h N
  rw [←primes_strip,Nat.add_comm,primes_strip] at a
  have e := Nat.lt_of_le_of_lt (pad_lower sched w (primes 5 N) (strip N 262144) []) a
  rw [den_append] at e
  exact Nat.lt_of_mul_lt_mul_right e

theorem sparse_exact {U : Slots} (ho : ∀ k n, U k n → Ordinary n)
    (nr : ∀ p, Leaf p → ¬repeated U p) (sm : few U) (N : Nat) :
    envelope sched (copies [1,3,6] U) (primes 5 N) [] < den sched (primes 5 N) :=
  extend_price (fun n => joined ho nr sm (primes_nodup _ _) (leaf_primes _)
    (strip_valid _ _) (tail_limit n) prefix_total) N

theorem primes_valid (N : Nat) : valid sched (primes 5 N) :=
  sched_valid _ (leaf_primes N)

theorem sparse_charge {U : Slots} (ho : ∀ k n, U k n → Ordinary n)
    (nr : ∀ p, Leaf p → ¬repeated U p) (sm : few U) (N : Nat) :
    charge [1,3,6] N sched U < den sched (primes 5 N) :=
  Nat.lt_of_le_of_lt (charge_envelope ho sched) (sparse_exact ho nr sm N)

/-- Every such three-slot cover with no singleton repeats has at least
four different tripled pair products, regardless of intersections. -/
theorem four_required {U : Slots} {N : Nat} {a : Nat → Nat → Int}
    (ho : ∀ k n, U k n → Ordinary n)
    (cov : ∀ y : Int, ∃ k n, k ∈ [1,3,6] ∧ n ≤ N ∧ U k n ∧ InClass (a k n) n y)
    (nr : ∀ p, Leaf p → ¬repeated U p) : ¬few U :=
  fun sm => Nat.not_le_of_gt (sparse_charge ho nr sm N) (charge_lower a (primes_valid _) ho cov)

end NDCSGeneral.Q3.DP
