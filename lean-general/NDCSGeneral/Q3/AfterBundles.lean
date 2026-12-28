import NDCSGeneral.Q3.AfterLimit
import NDCSGeneral.Q3.AfterSaving

namespace NDCSGeneral.Q3.After
open DP Three Sieve Grid Twenty Pure Tail
set_option maxHeartbeats 2000000

abbrev QuoteFn := ShapeFn → Nat

/-- Truncated omitted-success polynomial at a pivot. Both indices start at zero. -/
def partialLaw (B : Trials) (m : Nat) (f : Nat → Nat) :=
  dot (fun j => coeff failWt B j * f j) (List.replicate m 1) m

theorem partial_add (B : Trials) (m : Nat) (f g : Nat → Nat) :
    partialLaw B m (fun j => f j + g j) = partialLaw B m f + partialLaw B m g := by
  suffices ∀ L k, dot (fun j => coeff failWt B j * (f j + g j)) L k =
      dot (fun j => coeff failWt B j * f j) L k + dot (fun j => coeff failWt B j * g j) L k from
    this _ _
  intro L k
  induction k with
  | zero => rfl
  | succ k ih => rw [dot,dot,dot,ih,Nat.mul_add,Nat.add_mul]; omega

variable {A : LinearBill} {M : Nat} {Q : QuoteFn} {C : Curve}

theorem partial_linear (b : Positive A M) (n : Nat) (B : Trials) (m : Nat) (g : Nat → ShapeFn) :
    A n (fun x => partialLaw B m (fun j => g j x)) = partialLaw B m (fun j => A n (g j)) := by
  suffices ∀ L k, A n (fun x => dot (fun j => coeff failWt B j * g j x) L k) =
      dot (fun j => coeff failWt B j * A n (g j)) L k from this _ _
  intro L k
  induction k with
  | zero => simpa only [dot,Nat.zero_mul] using b.times n 0 id
  | succ k ih =>
    simp only [dot,Nat.mul_comm _ (DP.read L k),b.plus,b.times,ih]

theorem partial_convex (B : Trials) (m p h : Nat) :
    ConvexShape (fun x => partialLaw B m (fun j => scaleAt p (h+j) x)) := by
  intro x y z hxy
  suffices ∀ L k, 2*dot (fun j => coeff failWt B j * scaleAt p (h+j) x) L k ≤
      dot (fun j => coeff failWt B j * scaleAt p (h+j) y) L k +
      dot (fun j => coeff failWt B j * scaleAt p (h+j) z) L k from this _ _
  intro L k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have t := Nat.mul_le_mul_left (2*2^(h+k)) hxy
    rw [Nat.mul_add,Nat.mul_left_comm] at t
    have g : 2*scaleAt p (h+k) x ≤ scaleAt p (h+k) y + scaleAt p (h+k) z := by
      unfold scaleAt Grid.hinge; omega
    have e := Nat.mul_le_mul_right (DP.read L k) (Nat.mul_le_mul_left (coeff failWt B k) g)
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.add_mul, Nat.mul_assoc 2] at e
    rw [dot,dot,dot,Nat.mul_add]; omega

/-- Price the common omitted-success polynomial once, with all four vectors
fixed. The difference from the curve price is a guaranteed saving. -/
def discount (Q : QuoteFn) (C : Curve) (m p h : Nat) (B : Trials) :=
  partialLaw B m (fun j => price C p (h+j)) -
    Q (fun x => partialLaw B m (fun j => scaleAt p (h+j) x))

def slack (A : LinearBill) (C : Curve) : Score := fun p j n =>
  price C p j - A n (scaleAt p j)

theorem discount_le (b : Positive A M) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, Q (knot k) ≤ curve C (knot k)) (m p h n : Nat) (B : Trials) :
    discount Q C m p h B ≤ poly failWt B (fun j => slack A C p (h+j) n) := by
  have hi := ub _ (partial_convex B m p h) n
  rw [partial_linear b n B m (fun j => scaleAt p (h+j))] at hi
  have eq : (fun j => price C p (h+j)) =
      (fun j => A n (scaleAt p (h+j)) + slack A C p (h+j) n) := by
    funext j
    exact (Nat.add_sub_of_le (cap_from_knots b C (fun a k =>
      Nat.le_trans (ub _ (convex_knot k) a) (cap k)) p (h+j) n)).symm
  unfold discount
  rw [eq,partial_add]
  apply Nat.le_trans _ (poly_trunc B _ m)
  change _ ≤ partialLaw B m (fun j => slack A C p (h+j) n)
  omega

def sorted (H : Trials) := H.mergeSort fun a b => decide (failWt a ≤ failWt b)
def saving (Q : QuoteFn) (C : Curve) (m p : Nat) (H : Trials) (h : Nat) :=
  let I := (sorted H).take h
  let B := (sorted H).drop h
  if firstOK I B then factors failWt I * discount Q C m p h B else 0

def award (Q : QuoteFn) (C : Curve) (m t p : Nat) (H : Trials) :=
  partialLawSize H t (saving Q C m p H) / factors missWt H
where
  partialLawSize (H : Trials) (t : Nat) (g : Nat → Nat) :=
    dot (fun j => coeff missWt H j * g j) (List.replicate t 1) t

theorem award_le (b : Positive A M) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, Q (knot k) ≤ curve C (knot k)) (m t p : Nat) (H : Trials) :
    award Q C m t p H ≤ pivot (slack A C) p H := by
  apply Nat.le_of_mul_le_mul_left _ (miss_pos H)
  apply Nat.le_trans (Nat.mul_div_le ..)
  apply Nat.le_trans (poly_trunc H (saving Q C m p H) t)
  apply history_lower
  intro T R e
  unfold saving
  dsimp only
  split
  · next ok =>
    let I := (sorted H).take T.length
    let B := (sorted H).drop T.length
    have ab : I++B = sorted H := List.take_append_drop _ _
    have perm : (I++B).Perm (T++R) := by
      rw [ab]; exact (List.mergeSort_perm ..).trans e
    have sz : T.length = I.length := by
      have s := e.length_eq
      have l : (sorted H).length = H.length := (List.mergeSort_perm ..).length_eq
      simp only [List.length_append] at s
      simp only [I,List.length_take,l]; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ (discount_le b ub cap m p T.length (factors id T*p) B))
      (erase_first (first_sound I B ok) perm sz _)
  exact Nat.zero_le _

def awards (Q : QuoteFn) (C : Curve) (m t : Nat) : Trials → Trials → Nat
  | [], _ => 0
  | p::Y, H => den policy Y * award Q C m t p H + awards Q C m t Y (p::H)

theorem awards_le (b : Positive A M) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, Q (knot k) ≤ curve C (knot k)) (m t : Nat) (Y H : Trials) :
    awards Q C m t Y H ≤ history H (thin policy (slack A C) Y) := by
  induction Y generalizing H with
  | nil => exact Nat.zero_le _
  | cons p Y ih =>
    rw [awards,thin_step]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (award_le b ub cap ..)) (ih _)

end NDCSGeneral.Q3.After
