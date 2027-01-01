import NDCSGeneral.Q3.ProductBoxReduction
import NDCSGeneral.Q3.Pass14.Final14

namespace NDCSGeneral.Q3.ProductBox

/-- Q(3) for a finite product of arbitrary alphabets, with one cylinder per
nonempty support, and at least p values in coordinate p. -/
theorem product_box {X : Nat → Type} {qs : List Nat} {n : Nat}
    (B : System X qs n) (cov : CoversBox B) : BoxHit B :=
  of_arithmetic Fourteen.target B cov

/-- Original indexed arithmetic theorem recovered through the box statement. -/
theorem indexed_via_product_box {n : Nat} (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i, Sqfree (d i))
    (cov : ∀ x : Int, ∃ i, InClass (a i) (d i) x) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, InClass (a i) (d i) x ∧ InClass (a j) (d j) x :=
  arithmetic_of_box (fun B cov => product_box B cov) d a distinct gt sq cov

#print axioms product_box
#print axioms indexed_via_product_box
end NDCSGeneral.Q3.ProductBox
