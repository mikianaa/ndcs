import NDCS.Basic
import Mathlib.Algebra.Squarefree.Basic
import NDCSGeneral.Q3.Pass14.Final14

-- Interface to the original Mathlib-based NDCS definitions.
namespace NDCS

theorem gcd_two_or_three
    (D : Finset ℕ) (a : ℕ → ℤ) (gt : ∀ d ∈ D, 1 < d)
    (sq : ∀ d ∈ D, Squarefree d) (cov : Covers D a) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : ℤ, InClass (a d) d x ∧ InClass (a e) e x := by
  exact NDCSGeneral.Q3.Fourteen.finite D a
    ⟨D.toList,fun _ h => Finset.mem_toList.mpr h⟩ gt
    (fun d m k h => Nat.isUnit_iff.mp (sq d m k h)) cov

#print axioms gcd_two_or_three

end NDCS
