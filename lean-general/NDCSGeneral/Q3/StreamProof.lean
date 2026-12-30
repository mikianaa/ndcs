import NDCSGeneral.Q3.DeepCost

namespace NDCSGeneral.Q3.Stream
open DP Sieve Three Grid Tail After Deep
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def chosen (p : Nat) := decide (p ≤ 103)

def ordered (H : Trials) := Deep.ordered (H.filter chosen) ++ H.filter (fun p => !chosen p)

theorem arranged (H : Trials) :
    (H.filter chosen ++ H.filter (fun p => !chosen p)).Perm H := by
  induction H with
  | nil => exact .nil
  | cons p H ih =>
    by_cases t : chosen p
    · simpa [t] using ih.cons p
    simp [t]
    exact (List.perm_middle ..).trans (ih.cons p)

theorem ordered_perm (H : Trials) : (ordered H).Perm H :=
  ((Deep.ordered_perm _).append_right _).trans (arranged H)

def supply (p : Nat) (H : Trials) (h m : Nat) (f : ShapeFn) :=
  let I := (ordered H).take h
  let B := (ordered H).drop h
  weight * (coeff After.missWt H h * (factors After.failWt I *
    partialLaw B m (fun j => interp p (h+j) f)))

def backed (p : Nat) (H : Trials) (h m : Nat) (D : Shares) :=
  (keys D).all fun k => decide (due p H D (point k) ≤ supply p H h m (point k))

theorem supply_linear (p : Nat) (H : Trials) (h m : Nat) : PosLin (supply p H h m) := by
  constructor
  · intro f g a
    have e (j : Nat) : interp p (h+j) (fun i => f i + a*g i) =
        interp p (h+j) f + a * interp p (h+j) g := by
      simp only [interp,Nat.mul_add,Nat.mul_left_comm _ a]; omega
    simp only [supply,e,partialLaw]
    suffices ∀ L k, dot (fun j => coeff After.failWt ((ordered H).drop h) j *
        (interp p (h+j) f + a*interp p (h+j) g)) L k =
        dot (fun j => coeff After.failWt ((ordered H).drop h) j * interp p (h+j) f) L k +
        a*dot (fun j => coeff After.failWt ((ordered H).drop h) j * interp p (h+j) g) L k by
      rw [this]; simp only [Nat.mul_add,Nat.mul_left_comm _ a]
    intro L k
    induction k with
    | zero => simp [dot]
    | succ k ih =>
      rw [dot,dot,dot,ih,Nat.mul_add,Nat.add_mul,Nat.mul_add]
      grind
  intro f g le
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold partialLaw
  generalize List.replicate m 1 = L
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [dot,dot]
    apply Nat.add_le_add ih
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (le _)) (Nat.mul_le_mul_left _ (le _))))

theorem backed_sound {p h m : Nat} {H : Trials} {D : Shares}
    (ok : backed p H h m D) (f : ShapeFn) : due p H D f ≤ supply p H h m f := by
  simp only [backed,List.all_eq_true,decide_eq_true_eq] at ok
  let t : ShapeFn := fun k => if k ∈ keys D then f k else 0
  rw [on_keys (g := t) p H D (fun k hx => (if_pos hx).symm)]
  apply Nat.le_trans (lift_points (due_linear ..) (supply_linear ..) _ ok t
    (fun k e => if_neg e))
  apply (supply_linear ..).2
  intro k; unfold t; split <;> omega

def funded (D : Deep.Book) (p : Nat) (H : Trials) (t m : Nat) :=
  (List.range t).all fun h =>
    After.firstOK ((ordered H).take h) ((ordered H).drop h) && backed p H h m (D p h)

variable {A : LinearBill} {M : Nat} {C : Curve} {Q : QuoteFn} {D : Deep.Book} {p t m : Nat}
  {H X : Trials}

theorem funded_le (b : Positive A M) (cap : ∀ n k, A n (knot k) ≤ curve C (knot k))
    (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g) (ok : funded D p H t m) :
    den policy (p::H) * instalment Q C D p t ≤ weight * After.pivot (slack A C) p H := by
  let I := fun h => (ordered H).take h
  let B := fun h => (ordered H).drop h
  let f := fun h n => partialLaw (B h) m (fun j => slack A C p (h+j) n)
  let i := fun h => Classical.choose (least_exists (f h))
  let g := fun h => if After.firstOK (I h) (B h) then factors After.failWt (I h) * f h (i h) else 0
  have hist : poly After.missWt H g ≤
      factors After.missWt H * After.pivot (slack A C) p H := by
    apply After.history_lower
    intro T R e
    unfold g
    split
    · next ord =>
      have ab : I T.length ++ B T.length = ordered H := List.take_append_drop _ _
      have perm : (I T.length ++ B T.length).Perm (T++R) := by
        rw [ab]; exact (ordered_perm H).trans e
      have size : T.length = (I T.length).length := by
        have a := e.length_eq
        have c : (ordered H).length = H.length := (ordered_perm H).length_eq
        simp only [List.length_append] at a
        simp only [I,List.length_take,c]; omega
      apply Nat.le_trans _ (erase_first (After.first_sound _ _ ord) perm size _)
      apply Nat.mul_le_mul_left
      apply Nat.le_trans (Classical.choose_spec (least_exists (f T.length)) (factors id T*p))
      exact poly_trunc _ _ _
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (After.miss_pos H)
  rw [←Nat.mul_assoc,Nat.mul_comm (factors After.missWt H),Nat.mul_left_comm (factors After.missWt H)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left weight hist)
  apply aggregate _ g
  intro h l
  simp only [funded,List.all_eq_true,Bool.and_eq_true,List.mem_range] at ok
  have active : After.firstOK (I h) (B h) := (ok h l).1
  rw [show g h = _ from if_pos active]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (rebate_le b cap ub _ (i h)))
  have z := backed_sound (ok h l).2 (deficit A C (i h))
  simp only [supply,slack_eq b cap] at z
  exact z

def validBook (D : Deep.Book) (t m : Nat) : Trials → Trials → Bool
  | [], _ => true
  | p::X, H => funded D p H t m && validBook D t m X (p::H)

theorem receipts_le (b : Positive A M) (cap : ∀ n k, A n (knot k) ≤ curve C (knot k))
    (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g) (ok : validBook D t m X H) (Y : Trials) :
    den policy H * den policy (X++Y) * receipts Q C D t X ≤
      weight * After.history H (thin policy (slack A C) (X++Y)) := by
  induction X generalizing H with
  | nil => simp [receipts]
  | cons p X ih =>
    rw [validBook,Bool.and_eq_true] at ok
    rw [List.cons_append,After.thin_step,receipts,Nat.mul_add,Nat.mul_add weight]
    apply Nat.add_le_add
    · have e := Nat.mul_le_mul_left (den policy (X++Y)) (funded_le b cap ub ok.1)
      rw [den] at e
      rw [den]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    specialize ih ok.2
    rw [den] at ih
    rw [den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ih

theorem discount_bound {n : Nat} (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : validBook D t m (segment 23 n) []) :
    den policy Deep.route * receipts Q C D t (segment 23 n) ≤
      weight * thin policy (slack A C) Deep.route 0 1 := by
  have u := receipts_le b (knots b ub cap) ub ok (strip (23+n) (262121-n))
  rw [←strip_segment (b := 23) (n := n) (by omega),←strip_add,Nat.add_sub_of_le le,den,Nat.one_mul] at u
  unfold Deep.route
  rw [strip_segment (b := 23) (n := n) (by omega)] at u
  exact u


end NDCSGeneral.Q3.Stream
