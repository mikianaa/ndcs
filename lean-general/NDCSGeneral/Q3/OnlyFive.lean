import NDCSGeneral.Q3.SoloLate

namespace NDCSGeneral.Q3.DP
open Sieve Three Case4

variable {m : Case4} {U : Slots} {a b : Nat}

def limit4 (m : Case4) :=
  smallPrice m + total m solo14 + sideCredit m + mainCredit m + (z64-z1) + remainder

theorem solo_margin (h : Situation U m a b) : limit4 m < weight := by
  cases h <;> decide +kernel

theorem solo_credit (a : Nat) (m : Case4) :
    (if a ∈ primes 5 4096 then mainCredit m else 0) + lateCredit a ≤ mainCredit m := by
  unfold lateCredit
  split
  · rename_i e
    rw [if_neg (Nat.not_lt_of_ge (primes_mem.mp e).1),Nat.add_zero]
    exact Nat.le_refl _
  split <;> cases m <;> decide

theorem solo_exact (h : Situation U m a b) (N : Nat) :
    envelope sched (copies [1,3,6] U) (primes 5 N) [] < den sched (primes 5 N) := by
  apply extend_price
  intro n
  have pre := collect_stage (early_solo h) (solo_suffix h)
  rw [←primes_strip] at pre
  have st := (prefix_bound (g := base sched) (c := 3)
    (initial (τ := sched) (W := weight) (k := lastBin)) (primes_valid 262144)
    (fun p _ j _ => base_cap p j)).2
  have chk := prefix_total
  unfold compute at chk
  rw [chk,List.append_nil] at st
  have fin := with_tail st (tail_limit n) (by decide +kernel) (copies_max U)
  rw [den_reverse] at fin
  have z := collect_stage (z := remainder) pre fin
  have margin := solo_margin h
  unfold limit4 at margin
  have c := solo_credit a m
  have le :
      smallPrice m + total m solo14 + sideCredit m +
      (if a ∈ primes 5 4096 then mainCredit m else 0) +
      (z64-z1+lateCredit a) + remainder < weight := by omega
  have pos := den_pos (primes_valid (262144+n))
  rw [primes_strip] at pos
  have strict := Nat.lt_of_le_of_lt z (Nat.mul_lt_mul_of_pos_left le pos)
  rw [Nat.mul_comm _ weight] at strict
  exact Nat.lt_of_mul_lt_mul_left strict

theorem solo_charge (h : Situation U m a b) (ho : ∀ k n, U k n → Ordinary n) (N : Nat) :
    charge [1,3,6] N sched U < den sched (primes 5 N) :=
  Nat.lt_of_le_of_lt (charge_envelope ho sched) (solo_exact h N)

end NDCSGeneral.Q3.DP

namespace NDCSGeneral.Q3.Three
open Sieve DP

variable {U : Slots} {a N : Nat}

theorem marked_impossible (ho : ∀ k n, U k n → Ordinary n) (hx : cross U)
    (low : ∀ τ, valid τ (primes 5 N) → den τ (primes 5 N) ≤ charge [1,3,6] N τ U)
    (ha : Leaf a) (ra : repeated U a) (no : ¬triple U a)
    (must : ∀ r n, Leaf r → repeated U r → triple U n → r ∣ n) : False := by
  have only (p : Nat) (hp : Leaf p) (ne : p ≠ a) (rp : repeated U p) :=
    ne (unique_repeat ho (low duo (duo_valid (leaf_primes _))) must hp rp ha ra)
  have all (n : Nat) := must a n ha ra
  have l := low sched (primes_valid _)
  by_cases e : ∃ p, Leaf p ∧ p ≠ a ∧ triple U (p*a)
  · obtain ⟨p,hp,ne,t⟩ := e
    rw [Nat.mul_comm] at t
    exact Nat.not_le_of_gt (solo_charge (.paired ha hp (Ne.symm ne) all only no
      (fun _ => edge_forces hx ha hp t)) ho N) l
  exact Nat.not_le_of_gt (solo_charge (.ranked ha all only no
    (fun p hp ne t => e ⟨p,hp,ne,t⟩)) ho N) l

/-- The only surviving obstruction is a triple at five with all repeats through five. -/
theorem only_five (fail : ¬TripleRepeat) :
    ∃ (M : Nat) (V : Slots) (f : Nat → Nat → Int),
      (∀ k n, V k n → (k = 1 ∨ k = 3 ∨ k = 6) ∧ n ≤ M ∧ Ordinary n) ∧
      (∀ y : Int, ∃ k n, V k n ∧ InClass (f k n) n y) ∧ cross V ∧
      triple V 5 ∧ (∀ n, repeated V n → 5 ∣ n) ∧
      ∀ N, M ≤ N → ∀ τ, valid τ (primes 5 N) →
        den τ (primes 5 N) ≤ charge [1,3,6] N τ V := by
  obtain ⟨M,V,f,h,c,x,s,l⟩ := remaining_obstruction fail
  have ho := fun k n m => (h k n m).2.2
  cases s with
  | marked a ha ra no must =>
    exact False.elim (marked_impossible ho x (l M (Nat.le_refl _)) ha ra (no a ha) must)
  | centre p hp _ t all =>
    by_cases e : p=5
    · subst p; exact ⟨M,V,f,h,c,x,t,all,l⟩
    exact False.elim (Nat.not_le_of_gt (solo_charge (.centered hp e all) ho M)
      (l M (Nat.le_refl _) sched (primes_valid _)))

end NDCSGeneral.Q3.Three
