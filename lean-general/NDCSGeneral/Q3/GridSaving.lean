import NDCSGeneral.Q3.GridHistory

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three

def minimum (f : Vec → Nat) : List Vec → Nat
  | [] => 10^300
  | x::X => min (f x) (minimum f X)

theorem minimum_le (f : Vec → Nat) {x : Vec} {L : List Vec} (h : x ∈ L) :
    minimum f L ≤ f x := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    rw [minimum]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.min_le_left .. 
    exact Nat.le_trans (Nat.min_le_right ..) (ih m)

def fixedCost (r w : Vec) (U : List Nat) (p k : Nat) (B : Trials) (X Y : Vec) :=
  dot (fun l => coeff failWt B l * (tariff U p (k+l) -
    joint r w X Y (scaleAt p (k+l)))) (List.replicate 6 1) 6

def lesser (mixed : Bool) (r w : Vec) (U : List Nat) (p k : Nat) (B : Trials) :=
  minimum (fun x => minimum (fixedCost r w U p k B x) (options mixed)) (options mixed)

def floorCost (mixed : Bool) (r w : Vec) (U : List Nat) (p : Nat) (H : Trials) (k : Nat) :=
  let A := H.reverse.take k
  let B := H.reverse.drop k
  if firstOK A B then factors failWt A * lesser mixed r w U p k B else 0

variable {mixed : Bool} {F : Choice} {r w : Vec} {U : List Nat}

theorem fixed_lower (cap : Allowed mixed F) (p k d : Nat) (B : Trials) :
    lesser mixed r w U p k B ≤ poly failWt B (fun l => gap r w U F p (k+l) d) := by
  unfold lesser
  apply Nat.le_trans (minimum_le _ (cap d))
  apply Nat.le_trans (minimum_le _ (cap (d*7)))
  exact poly_trunc B _ 6

theorem pivot_lower (cap : Allowed mixed F) (H : Trials) (p : Nat) :
    poly missWt H (floorCost mixed r w U p H) ≤ factors missWt H * pivot (gap r w U F) p H := by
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
      exact Nat.le_trans (Nat.mul_le_mul_left _ (fixed_lower (r := r) (w := w) (U := U) cap p T.length
        (factors id T*p) B)) (erase_first (first_sound A B ok) perm sz _)
  exact Nat.zero_le _


def divisor (p : Nat) (H : Trials) := den plan (p::H) * factors missWt H
def refund (mixed : Bool) (r w : Vec) (U : List Nat) (p : Nat) (H : Trials) (k : Nat) :=
  weight * (coeff missWt H k * floorCost mixed r w U p H k) / divisor p H

def refunds (mixed : Bool) (r w : Vec) (U : List Nat) (p : Nat) (H : Trials) :=
  refund mixed r w U p H 0 + refund mixed r w U p H 1 + refund mixed r w U p H 2

theorem refund_le (mixed : Bool) (r w : Vec) (U : List Nat) (p : Nat) (H : Trials) (k : Nat) :
    divisor p H * refund mixed r w U p H k ≤ weight * (coeff missWt H k * floorCost mixed r w U p H k) :=
  Nat.mul_div_le .. 

theorem refunds_le (cap : Allowed mixed F) (H : Trials) (p : Nat) :
    den plan (p::H) * refunds mixed r w U p H ≤ weight * pivot (gap r w U F) p H := by
  apply Nat.le_of_mul_le_mul_left _ (miss_pos H)
  rw [←Nat.mul_assoc,Nat.mul_comm (factors missWt H),Nat.mul_left_comm (factors missWt H)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pivot_lower (r := r) (w := w) (U := U) cap H p))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (poly_trunc H _ 3))
  unfold refunds
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (refund_le mixed r w U p H 0)
    (refund_le mixed r w U p H 1)) (refund_le mixed r w U p H 2))
  rw [←Nat.mul_add,←Nat.mul_add]
  simp [dot,DP.read]

def collect (mixed : Bool) (r w : Vec) (U : List Nat) : Trials → Trials → Nat
  | [], _ => 0
  | p::X, H => refunds mixed r w U p H + collect mixed r w U X (p::H)


theorem collect_bound (cap : Allowed mixed F) (X Y H : Trials) :
    den plan H * den plan (X++Y) * collect mixed r w U X H ≤
      weight * history H (thin plan (gap r w U F) (X++Y)) := by
  induction X generalizing H with
  | nil => simp [collect]
  | cons p X ih =>
    rw [List.cons_append,thin_step,collect,Nat.mul_add,Nat.mul_add weight]
    apply Nat.add_le_add
    · have e := Nat.mul_le_mul_left (den plan (X++Y)) (refunds_le (r := r) (w := w) (U := U) cap H p)
      rw [den] at e
      rw [den]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    specialize ih (p::H)
    rw [den] at ih
    rw [den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ih


theorem collect_price (cap : Allowed mixed F) (n : Nat) (le : n ≤ 262137) :
    den plan route * collect mixed r w U (segment 7 n) [] ≤
    weight*thin plan (gap r w U F) route 0 1 := by
  have h := collect_bound (r := r) (w := w) (U := U) cap (strip 7 n) (strip (7+n) (262137-n)) []
  rw [←strip_add,Nat.add_sub_of_le le,strip_segment (b := 7) (n := n) (by omega),den,Nat.one_mul] at h
  exact h

end NDCSGeneral.Q3.Grid
