import NDCSGeneral.Q3.TwentyHistory

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid

abbrev Book := Vec → List Nat

variable {F : Choice} {Q : Book} {U : List Nat}
def gap (U : List Nat) (Q : Book) (F : Choice) (p j d : Nat) :=
  tariff U p j - tariff (Q (F d)) p j

def fixedCost (U : List Nat) (Q : Book) (p k : Nat) (B : Trials) (X : Vec) :=
  dot (fun l => coeff failWt B l * (tariff U p (k+l) -
    tariff (Q X) p (k+l))) (List.replicate 6 1) 6

def lesser (U : List Nat) (Q : Book) (p k : Nat) (B : Trials) :=
  minimum (fixedCost U Q p k B) (options false)

def floorCost (U : List Nat) (Q : Book) (p : Nat) (H : Trials) (k : Nat) :=
  let A := H.reverse.take k
  let B := H.reverse.drop k
  if firstOK A B then factors failWt A * lesser U Q p k B else 0

theorem fixed_lower (cap : Allowed false F) (p k d : Nat) (B : Trials) :
    lesser U Q p k B ≤ poly failWt B (fun l => gap U Q F p (k+l) d) := by
  unfold lesser
  apply Nat.le_trans (minimum_le _ (cap d))
  exact poly_trunc B _ 6

theorem pivot_lower (cap : Allowed false F) (H : Trials) (p : Nat) :
    poly missWt H (floorCost U Q p H) ≤ factors missWt H * pivot (gap U Q F) p H := by
  apply history_lower
  intro T R e
  unfold floorCost
  dsimp only
  split
  · next ok =>
      let A := H.reverse.take T.length
      let B := H.reverse.drop T.length
      have ab : A++B = H.reverse := List.take_append_drop _ _
      have perm : (A++B).Perm (T++R) := ab ▸ List.Perm.trans (List.reverse_perm _) e
      have sz : T.length = A.length := by
        have le := e.length_eq
        simp only [List.length_append] at le
        simp [A]; omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ (fixed_lower (Q := Q) (U := U) cap p T.length
        (factors id T*p) B)) (erase_first (first_sound A B ok) perm sz _)
  exact Nat.zero_le _


def divisor (p : Nat) (H : Trials) := den policy (p::H) * factors missWt H
def refund (U : List Nat) (Q : Book) (p : Nat) (H : Trials) (k : Nat) :=
  weight * (coeff missWt H k * floorCost U Q p H k) / divisor p H

def refunds (U : List Nat) (Q : Book) (p : Nat) (H : Trials) :=
  refund U Q p H 0 + refund U Q p H 1 + refund U Q p H 2

theorem refund_le (U : List Nat) (Q : Book) (p : Nat) (H : Trials) (k : Nat) :
    divisor p H * refund U Q p H k ≤ weight * (coeff missWt H k * floorCost U Q p H k) :=
  Nat.mul_div_le .. 

theorem refunds_le (cap : Allowed false F) (H : Trials) (p : Nat) :
    den policy (p::H) * refunds U Q p H ≤ weight * pivot (gap U Q F) p H := by
  apply Nat.le_of_mul_le_mul_left _ (miss_pos H)
  rw [←Nat.mul_assoc,Nat.mul_comm (factors missWt H),Nat.mul_left_comm (factors missWt H)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pivot_lower (Q := Q) (U := U) cap H p))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (poly_trunc H _ 3))
  unfold refunds
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (refund_le U Q p H 0)
    (refund_le U Q p H 1)) (refund_le U Q p H 2))
  rw [←Nat.mul_add,←Nat.mul_add]
  simp [dot,DP.read]

def collect (U : List Nat) (Q : Book) : Trials → Trials → Nat
  | [], _ => 0
  | p::X, H => refunds U Q p H + collect U Q X (p::H)


theorem collect_bound (cap : Allowed false F) (X Y H : Trials) :
    den policy H * den policy (X++Y) * collect U Q X H ≤
      weight * history H (thin policy (gap U Q F) (X++Y)) := by
  induction X generalizing H with
  | nil => simp [collect]
  | cons p X ih =>
    rw [List.cons_append,thin_step,collect,Nat.mul_add,Nat.mul_add weight]
    apply Nat.add_le_add
    · have e := Nat.mul_le_mul_left (den policy (X++Y)) (refunds_le (Q := Q) (U := U) cap H p)
      rw [den] at e
      rw [den]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    specialize ih (p::H)
    rw [den] at ih
    rw [den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ih


theorem collect_price (cap : Allowed false F) (n : Nat) (le : n ≤ 262133) :
    den policy route * collect U Q (segment 11 n) [] ≤
    weight*thin policy (gap U Q F) route 0 1 := by
  have h := collect_bound (Q := Q) (U := U) cap (strip 11 n) (strip (11+n) (262133-n)) []
  rw [←strip_add,Nat.add_sub_of_le le,strip_segment (b := 11) (n := n) (by omega),den,Nat.one_mul] at h
  exact h

end NDCSGeneral.Q3.Twenty
