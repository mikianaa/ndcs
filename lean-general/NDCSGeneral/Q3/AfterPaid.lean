import NDCSGeneral.Q3.AfterBundles
namespace NDCSGeneral.Q3.After
open Grid Twenty Pure DP Three Sieve Tail

variable {A : LinearBill} {M : Nat} {Q : QuoteFn} {C : Curve} {Y Z : Trials}
    {r w : Vec} {F G : Choice} {τ : Schedules}

theorem pay_once (b : Positive A M) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, Q (knot k) ≤ curve C (knot k)) (m t : Nat) (Y : Trials) :
    thin policy (fun p j n => A n (scaleAt p j)) Y 0 1 + awards Q C m t Y [] ≤
      thin policy (fun p j _ => price C p j) Y 0 1 := by
  have k : awards Q C m t Y [] ≤ thin policy (slack A C) Y 0 1 :=
    awards_le b ub cap m t Y []
  apply Nat.le_trans (Nat.add_le_add_left k _)
  rw [←thin_plus]
  apply Nat.le_of_eq
  congr 1
  funext p j n
  exact Nat.add_sub_of_le (cap_from_knots b C (fun a k =>
    Nat.le_trans (ub _ (convex_knot k) a) (cap k)) p j n)

theorem cheaper (b : Positive A M) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, Q (knot k) ≤ curve C (knot k)) (m t : Nat) (ok : valid policy Y)
    (lim : Limit policy Z weight (rate 0)) :
    weight * thin policy (fun p j n => A n (scaleAt p j)) (Y++Z) 0 1 +
      weight * awards Q C m t Y [] * den policy Z ≤
    (weight * thin policy (fun p j _ => price C p j) Y 0 1 +
      rate 0*moment3 C*growth policy Y)*den policy Z := by
  have z := extend_limit ok lim _ C (cap_from_knots b C (fun a k =>
    Nat.le_trans (ub _ (convex_knot k) a) (cap k)))
  apply Nat.le_trans (Nat.add_le_add_right z _)
  rw [←Nat.add_mul,Nat.add_right_comm,←Nat.mul_add]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (pay_once b ub cap m t Y)) _)

/-- Necessary inequality with the common-shape saving computed from just
the pivot, the previous ordinary primes and the selection size. -/
def AllSavings (r : Vec) (F G : Choice) (M : Nat) :=
  ∀ n, M ≤ 11+n → ∀ τ : Schedules,
    (∀ e ∈ coords, legal (τ e) (strip 11 n)) →
    ∀ X Y Z, X++(Y++Z) = strip 11 n → Common τ (Y++Z) → valid policy Y →
    Limit policy Z weight (rate 0) → 0 < den policy Z →
    ∀ w C, let Q := groupPrice r (allocate F G 11) (allocate F G 77) w τ X.reverse
      (∀ k, Q (knot k) ≤ curve C (knot k)) → ∀ m t,
      weight*(den policy Y * target r (allocate F G 11) (allocate F G 77) (weightAt w τ X)) +
        weight * awards Q C m t Y [] ≤
      weight*(den policy Y * early r w F G τ X []) +
        (weight * thin policy (fun p j _ => price C p j) Y 0 1 +
          rate 0*moment3 C*growth policy Y)

theorem all_savings (hf : Allowed false F) (hg : Allowed false G)
    (h : Weighted r F G M) : AllSavings r F G M := by
  intro n le τ v X Y Z eq cm ok lim pos w C Q cap m t
  have b := reduced h le v X eq cm w
  rw [den_append] at b
  have law : later r w F G τ X.reverse =
      fun p j n => chargeAt r w F G τ X.reverse n (scaleAt p j) :=
    funext fun p => funext fun j => funext fun n => law_eq ..
  rw [law] at b
  have k := cheaper (charge_positive hf hg r w τ X.reverse)
    (fun _ cv => price_max hf hg _ _ _ _ cv) cap m t ok lim
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul,Nat.add_mul]
  have z := Nat.mul_le_mul_left weight b
  rw [Nat.mul_add] at z
  apply Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) z) _)
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) k

end NDCSGeneral.Q3.After
