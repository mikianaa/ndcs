import NDCSGeneral.Q3.ForwardSteps
import NDCSGeneral.Q3.FortyJoin

namespace NDCSGeneral.Q3.Forward
open Sieve DP Three

variable {q c z : Nat} {X : Trials} {τ : Nat → Nat}

theorem insert (m : q ∈ X) (v : valid τ X) :
    den τ X = (2*q-τ q)*den τ (X.erase q) ∧
    ∀ c, (2*q-τ q)*envelope τ (fun _ => c) (X.erase q) [] ≤ envelope τ (fun _ => c) X [] := by
  induction X with
  | nil => contradiction
  | cons p X ih =>
    by_cases e : p = q
    · subst p
      rw [List.erase_cons_head,den]
      refine ⟨rfl,?_⟩
      intro c
      rw [envelope,twice]
      have h := (envelope_order (X := X) (v := fun _ => c) (w := fun _ => 2*c)
        (σ := τ) (τ := τ) (fun _ => show c ≤ 2*c by omega) (fun _ _ => rfl) []).2
      have d := v q (by simp)
      have f : 2*q-τ q-2+2 = 2*q-τ q := by omega
      have a := congrArg (fun n => n * envelope τ (fun _ => c) X []) f
      dsimp only at a
      rw [Nat.add_mul] at a
      omega
    obtain ⟨d,h⟩ := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e)) (valid_cons v)
    rw [List.erase_cons_tail (by simp [e]),den,den,d]
    refine ⟨Nat.mul_left_comm ..,?_⟩
    intro c
    rw [envelope,envelope,d,twice,twice,Nat.mul_add,Nat.mul_add (2*q-τ q),
      Nat.mul_left_comm (2*q-τ q) (_ - τ p),Nat.mul_left_comm (2*q-τ q) 2,
      Nat.mul_left_comm (2*q-τ q) (2*p-τ p-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (h _)))
      (Nat.mul_le_mul_left _ (h _))

theorem dummy (h : Small τ X c z) (m : q ∈ X) (v : valid τ X) :
    Small τ (X.erase q) c z := by
  obtain ⟨d,t⟩ := insert m v
  unfold Small at *
  rw [d,Nat.mul_left_comm z] at h
  have := v q m
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*q-τ q)
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (t c)) h

theorem first (n : Nat) : primes 5 (11+(262133+n)) = 5::7::11::suffix n := by
  have h : primes 5 11 = [5,7,11] := by
    have z : primes 5 0 = [] := by simp [primes]
    rw [show 11=0+11 from rfl,primes_strip,z,List.nil_append,strip_segment (by decide)]
    decide +kernel
  rw [primes_strip,h]; rfl

theorem legal (n : Nat) : valid front (primes 5 (11+(262133+n))) := by
  rw [first]
  intro p m
  simp only [List.mem_cons] at m
  rcases m with rfl|rfl|rfl|m
  · decide
  · decide
  · decide
  rw [front,if_neg (by have := (strip_mem.mp m).1; omega)]
  exact Twenty.valid_policy 11 (262133+n) p m

def ceiling (X : Trials) (r : Nat) :=
  envelope front (fun _ => 5) X [] + (r-1)*envelope front (fun _ => 1) X [] < r*den front X

theorem upper (n : Nat) (hq : Leaf q) (l : 11 ≤ q) (m : q ∈ primes 5 (11+(262133+n))) :
    ∃ r, 1 ≤ r ∧ r+4 ≤ q ∧ ceiling ((primes 5 (11+(262133+n))).erase q) r := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := prices n forty_run
  have v := legal n
  have pos := den_pos (τ := front) (X := (primes 5 (11+(262133+n))).erase q)
    (fun p h => v p (List.mem_of_mem_erase h))
  by_cases e : q = 11
  · subst q
    refine ⟨7,by decide,by decide,?_⟩
    rw [first] at pos ⊢
    have eq : (5::7::11::suffix n).erase 11 = 5::7::suffix n := rfl
    rw [eq] at pos ⊢
    unfold Small at a b
    unfold ceiling
    omega
  have nq : q ≠ 12 := by rintro rfl; have := hq.2 2 (by decide); omega
  refine ⟨9,by decide,by omega,?_⟩
  rw [←first] at c d
  have u := dummy c m v
  have w := dummy d m v
  unfold Small at u w
  unfold ceiling
  omega

end NDCSGeneral.Q3.Forward
