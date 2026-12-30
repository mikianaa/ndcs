import NDCSGeneral.Q3.DeepRow

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 2500000

theorem least_exists (f : Nat → Nat) : ∃ n, ∀ j, f n ≤ f j := by
  suffices ∀ v k, f k = v → ∃ n, ∀ j, f n ≤ f j from this _ 0 rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro k e
    by_cases h : ∀ j, f k ≤ f j
    · exact ⟨k,h⟩
    obtain ⟨j,l⟩ := Classical.not_forall.mp h
    exact ih (f j) (by omega) j rfl

/-- One book can be reused for any choice of point weights and thresholds. -/
abbrev Book := Nat → Nat → Shares

def funded (D : Book) (p : Nat) (H : Trials) (t m : Nat) :=
  (List.range t).all fun h =>
    After.firstOK ((ordered H).take h) ((ordered H).drop h) && backed p H h m (D p h)

def instalment (Q : QuoteFn) (C : Curve) (D : Book) (p t : Nat) :=
  tally (List.range t) fun h => rebate Q C (D p h)

variable {A : LinearBill} {M : Nat} {C : Curve} {Q : QuoteFn} {D : Book} {p t m : Nat}
  {H X : Trials}

theorem aggregate (f g : ShapeFn) (n a b : Nat) (le : ∀ j < n, a * f j ≤ b * (coeff After.missWt H j * g j)) :
    a * tally (List.range n) f ≤ b * poly After.missWt H g := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (poly_trunc H g n))
  suffices ∀ l, l ≤ n → a * tally (List.range l) f ≤
    b * dot (fun j => coeff After.missWt H j * g j) (List.replicate n 1) l from this _ (Nat.le_refl _)
  intro l
  induction l with
  | zero => simp [tally,dot]
  | succ l ih =>
    intro z
    have hl : l < n := z
    rw [List.range_succ,dot,Nat.mul_add b]
    simp only [tally,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,Nat.mul_add a]
    apply Nat.add_le_add (ih (by omega))
    simpa [DP.read,hl] using le l hl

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

def validBook (D : Book) (t m : Nat) : Trials → Trials → Bool
  | [], _ => true
  | p::X, H => funded D p H t m && validBook D t m X (p::H)

def receipts (Q : QuoteFn) (C : Curve) (D : Book) (t : Nat) : Trials → Nat
  | [] => 0
  | p::X => instalment Q C D p t + receipts Q C D t X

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

end NDCSGeneral.Q3.Deep
