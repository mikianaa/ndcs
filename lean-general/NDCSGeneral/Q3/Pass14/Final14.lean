import NDCSGeneral.Q3.Pass14.AllBooks
import NDCSGeneral.Q3.Pass14.Reserve

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

theorem lastPure : Thirteen.LastPure := no_left paidLast
theorem target : Target := Thirteen.reduced lastPure

theorem finite {α : Type} [Membership Nat α]
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  Nine.finite_cover target D a finite gt sq cov
theorem indexed {n : Nat} (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i k, k*k ∣ d i → k=1)
    (cov : ∀ x : Int, ∃ i, x % (d i : Int) = a i % (d i : Int)) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, x % (d i : Int) = a i % (d i : Int) ∧ x % (d j : Int) = a j % (d j : Int) :=
  Twelve.indexed target d a distinct gt sq cov


end NDCSGeneral.Q3.Fourteen
