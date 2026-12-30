import NDCSGeneral.Q3.Selected

namespace NDCSGeneral.Q3.Three
open DP Sieve

def firstOK : Trials → Trials → Bool
  | [], _ => true
  | a::A, B => (A++B).all (fun t => decide (failWt a ≤ failWt t)) && firstOK A B

theorem first_sound (A B : Trials) (ok : firstOK A B) : First failWt A B := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    simp only [firstOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,ih ok.2⟩

def fourMin (f : Nat → Nat) := min (min (f 0) (f 1)) (min (f 2) (f 3))

theorem fourMin_le (f : Nat → Nat) {x : Nat} (h : x ≤ 3) : fourMin f ≤ f x := by
  unfold fourMin
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl <;> omega

def shortSum (B : Trials) (g : Nat → Nat) :=
  dot (fun l => coeff failWt B l * g l) (List.replicate 6 1) 6

/-- Both allocation values are chosen outside the entire six-term sum. -/
def fixedCost (p k : Nat) (B : Trials) (i j : Nat) :=
  shortSum B (fun l => ceiling5 3 6 38 62 four p (k+l) -
    pointScore 3 6 38 62 four p (k+l) i j)

def floorCost (p : Nat) (H : Trials) (k : Nat) :=
  let A := H.reverse.take k
  let B := H.reverse.drop k
  if p ≤ 509 ∧ firstOK A B then
    factors failWt A * fourMin (fun i => fourMin (fixedCost p k B i))
  else 0

def cost (x : Nat → Nat) := gap5 3 6 38 62 four x

theorem fixed_lower {x : Nat → Nat} (cap : ∀ d, x d ≤ 3) (p k d : Nat)
    (hp : p ≤ 509) (B : Trials) :
    fourMin (fun i => fourMin (fixedCost p k B i)) ≤
      poly failWt B (fun l => cost x p (k+l) d) := by
  apply Nat.le_trans (fourMin_le _ (cap d))
  apply Nat.le_trans (fourMin_le _ (cap (d*7)))
  have eq : (fun l => cost x p (k+l) d) = fun l =>
      ceiling5 3 6 38 62 four p (k+l) -
      pointScore 3 6 38 62 four p (k+l) (x d) (x (d*7)) := by
    funext l
    simp [cost,gap5,hp,jointScore,pointScore,rowScore,scaled,bundle,firstRow,secondRow]
  rw [eq]
  exact poly_trunc B _ 6

theorem pivot_lower {x : Nat → Nat} (cap : ∀ d, x d ≤ 3) (H : Trials) (p : Nat) :
    poly missWt H (floorCost p H) ≤ factors missWt H * pivot (cost x) p H := by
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
      exact Nat.le_trans (Nat.mul_le_mul_left _ (fixed_lower cap p T.length
        (factors id T*p) ok.1 B)) (erase_first (first_sound A B ok.2) perm sz _)
  exact Nat.zero_le _

def divisor (p : Nat) (H : Trials) := den four (p::H) * factors missWt H
def refund (p : Nat) (H : Trials) (k : Nat) :=
  1800 * (weight * (coeff missWt H k * floorCost p H k) / (1800 * divisor p H))

def refunds (p : Nat) (H : Trials) := refund p H 0 + refund p H 1 + refund p H 2

theorem refund_le (p : Nat) (H : Trials) (k : Nat) :
    divisor p H * refund p H k ≤ weight * (coeff missWt H k * floorCost p H k) := by
  unfold refund
  rw [←Nat.mul_assoc,Nat.mul_comm (divisor p H)]
  exact Nat.mul_div_le .. 

theorem refunds_le {x : Nat → Nat} (cap : ∀ d, x d ≤ 3) (H : Trials) (p : Nat) :
    den four (p::H) * refunds p H ≤ weight * pivot (cost x) p H := by
  apply Nat.le_of_mul_le_mul_left _ (miss_pos H)
  rw [←Nat.mul_assoc,Nat.mul_comm (factors missWt H),Nat.mul_left_comm (factors missWt H)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pivot_lower cap H p))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (poly_trunc H _ 3))
  unfold refunds
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (refund_le p H 0)
    (refund_le p H 1)) (refund_le p H 2))
  rw [←Nat.mul_add,←Nat.mul_add]
  simp [dot,DP.read]

def collect : Trials → Trials → Nat
  | [], _ => 0
  | p::X, H => refunds p H + collect X (p::H)

end NDCSGeneral.Q3.Three
