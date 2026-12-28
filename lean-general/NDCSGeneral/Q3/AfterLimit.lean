import NDCSGeneral.Q3.AfterGroups

namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Sieve Three Tail

theorem thin_keep (F : Score) (X Y : Trials) (j d : Nat) :
    thin policy F X j d * den policy Y ≤ thin policy F (X++Y) j d := by
  induction X generalizing j d with
  | nil => simp [thin]
  | cons p X ih =>
    rw [List.cons_append,thin,thin,den_append,Nat.add_mul,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc,Nat.mul_assoc (2*p-policy p-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ih ..))
      (ih ..)) (Nat.mul_le_mul_left _ (ih ..))

theorem extend_limit {Y Z : Trials} (ok : valid policy Y) (tail : Limit policy Z weight (rate 0))
    (A : Score) (C : Curve) (le : ∀ p j n, A p j n ≤ price C p j) :
    weight*thin policy A (Y++Z) 0 1 ≤
      (weight*thin policy A Y 0 1 + rate 0*moment3 C*growth policy Y)*den policy Z := by
  let B : Score := fun p j n => price C p j - A p j n
  have eq (T : Trials) : thin policy (fun p j _ => price C p j) T 0 1 =
      thin policy A T 0 1 + thin policy B T 0 1 := by
    rw [←thin_plus]
    congr 1
    funext p j n
    exact (Nat.add_sub_of_le (le p j n)).symm
  have h := continuation_price C Y Z ok tail
  rw [eq,eq,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc weight (thin policy B Y 0 1)] at h
  have := Nat.mul_le_mul_left weight (thin_keep B Y Z 0 1)
  rw [Nat.add_mul]; omega

theorem cap_from_knots {A : LinearBill} {M : Nat} (pos : Positive A M) (C : Curve)
    (le : ∀ n k, A n (knot k) ≤ curve C (knot k)) (p j n : Nat) :
    A n (scaleAt p j) ≤ price C p j := by
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-policy p%e)*knot (policy p/e) x +
      policy p%e*knot (policy p/e+1) x := funext (interpolated e (policy p) he)
  rw [price,eq,pos.plus,pos.times,pos.times,curve_linear]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le ..)) (Nat.mul_le_mul_left _ (le ..))

variable {r w : Vec} {F G : Choice} {τ : Schedules} {H Y Z : Trials}

theorem convex_knot (k : Nat) : ConvexShape (knot k) := by
  intro x y z h; unfold knot; omega

/-- The same four corners are fixed within each shape and selected prefix.
No finiteness restriction on the continuation length is needed. -/
theorem suffix {L : List Nat} {U : List ShapeFn} {D B : Nat} {share : Nat → ShapeFn → Nat}
    (hf : Allowed false F) (hg : Allowed false G) (ok : valid policy Y)
    (lim : Limit policy Z weight (rate 0))
    (group : Grouping (20*2^H.length) Y L U D B share)
    (cv : ∀ g ∈ U, ConvexShape g) (C : Curve)
    (cap : ∀ k, groupPrice r (allocate F G 11) (allocate F G 77) w τ H (knot k) ≤ curve C (knot k)) :
    D*(weight*thin policy (later r w F G τ H) (Y++Z) 0 1) ≤
      (weight*(B*tally U (groupPrice r (allocate F G 11) (allocate F G 77) w τ H)) +
       D*(rate 0*moment3 C*growth policy Y))*den policy Z := by
  have pos := charge_positive hf hg r w τ H
  have b := transport group pos (groupPrice r (allocate F G 11) (allocate F G 77) w τ H)
    (fun g h n _ => price_max hf hg _ _ _ _ (cv g h) n)
  have e := extend_limit ok lim _ C (cap_from_knots pos C
    (fun n k => Nat.le_trans (price_max hf hg _ _ _ _ (convex_knot k) n) (cap k)))
  have eq : later r w F G τ H = fun p j n => chargeAt r w F G τ H n (scaleAt p j) :=
    funext fun p => funext fun j => funext fun n => law_eq .. 
  rw [eq]
  apply Nat.le_trans (Nat.mul_le_mul_left D e)
  rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm D weight]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.le_refl _))

variable {M : Nat}

/-- Sufficient, purely list-based version of the support condition. -/
theorem listed {L : List Nat} {U : List ShapeFn} {D B : Nat} {share : Nat → ShapeFn → Nat}
    (full : productList Y 1 ⊆ L)
    (maj : ∀ n ∈ L, ∀ x, x ≤ M → D * component Y n x ≤ tally U (fun g => share n g * g x))
    (budget : ∀ g ∈ U, tally L (fun n => share n g) ≤ B) :
    Grouping M Y L U D B share :=
  ⟨products_cover Y 1 full,maj,budget⟩

/-- Denominators D, B include any integer scaling of the shape tables.
A strictly reversed comparison is a sufficient exclusion test. -/
def AllGroups (r : Vec) (F G : Choice) (M : Nat) :=
  ∀ n, M ≤ 11+n → ∀ τ : Schedules,
    (∀ e ∈ coords, legal (τ e) (strip 11 n)) →
    ∀ X Y Z, X++(Y++Z) = strip 11 n → Common τ (Y++Z) → valid policy Y →
    Limit policy Z weight (rate 0) → 0 < den policy Z →
    ∀ L U D B (share : Nat → ShapeFn → Nat), productList Y 1 ⊆ L →
    (∀ n ∈ L, ∀ x, x ≤ 20*2^X.reverse.length →
      D * component Y n x ≤ tally U (fun g => share n g * g x)) →
    (∀ g ∈ U, tally L (fun n => share n g) ≤ B) →
    (∀ g ∈ U, ConvexShape g) → ∀ w C,
    (∀ k, groupPrice r (allocate F G 11) (allocate F G 77) w τ X.reverse (knot k) ≤ curve C (knot k)) →
    D*(weight*(den policy Y * target r (allocate F G 11) (allocate F G 77) (weightAt w τ X))) ≤
    D*(weight*(den policy Y * early r w F G τ X [])) +
      (weight*(B*tally U (groupPrice r (allocate F G 11) (allocate F G 77) w τ X.reverse)) +
       D*(rate 0*moment3 C*growth policy Y))

theorem all_groups {M : Nat} (hf : Allowed false F) (hg : Allowed false G)
    (h : Weighted r F G M) : AllGroups r F G M := by
  intro n le τ v X Y Z eq cm ok lim pos L U D B share full maj budget cv w C cap
  have b := reduced h le v X eq cm w
  rw [den_append] at b
  have t := suffix hf hg ok lim (listed full maj budget) cv C cap
  apply Nat.le_of_mul_le_mul_right _ pos
  have z := Nat.mul_le_mul_left D (Nat.mul_le_mul_left weight b)
  rw [Nat.mul_add weight,Nat.mul_add D] at z
  rw [Nat.add_mul]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans z (Nat.add_le_add (Nat.le_of_eq ?_) t))
  · ac_rfl
  ac_rfl

end NDCSGeneral.Q3.After
