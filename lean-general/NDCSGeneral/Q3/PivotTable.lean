import NDCSGeneral.Q3.Adaptive

namespace NDCSGeneral.Q3.Pure
open DP Three Twenty Grid

abbrev Schedules := Coord → Nat → Nat

def entry (r u v : Vec) (τ : Schedules) (p : Nat) (T R : Trials)
    (x y z t : Vec) (e : Coord) :=
  5^T.length * skipLaw (τ e) R (fun l => bill (e r) (11-e u) (e v)
    (hinge (10*2^(T.length+l)) (τ e p)) (e x) (e y) (e z) (e t))

def jointEntry (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials)
    (x y z t : Vec) := vs w (entry r u v τ p T R x y z t)

def menu (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials) (a : Vec) :=
  let priceX := fun x => peak fun y => peak fun z => peak fun t => jointEntry r u v w τ p T R x y z t
  if T = [] then priceX a else peak priceX

theorem mid_price (r m v d b x y z t i j k l : Nat) :
    2*bill r m v (hinge d b) (avg x i) (avg y j) (avg z k) (avg t l) ≤
      bill r m v (hinge d b) x y z t + bill r m v (hinge d b) i j k l := by
  have h := Nat.mul_le_mul_left ((r-1)*(m-1)-v) (convex d b (avg x i) x i (by unfold avg; omega))
  have u := Nat.mul_le_mul_left (m-1)
    (convex d b (avg x i+avg y j) (x+y) (i+j) (by unfold avg; omega))
  have n := Nat.mul_le_mul_left (r-1)
    (convex d b (avg x i+avg z k) (x+z) (i+k) (by unfold avg; omega))
  have q := convex d b (avg x i+avg y j+avg z k+avg t l) (x+y+z+t) (i+j+k+l) (by unfold avg; omega)
  simp only [bill,pool,Nat.mul_add,Nat.mul_left_comm _ 2] at h u n ⊢
  omega

theorem skip_mono (τ : Nat → Nat) (R : Trials) {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) :
    skipLaw τ R f ≤ skipLaw τ R g := by
  induction R generalizing f g with
  | nil => exact h 0
  | cons p R ih =>
    rw [skipLaw,skipLaw]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun i => h (i+1)))) (Nat.mul_le_mul_left _ (ih h))

variable {r u v w x y z t a : Vec} {τ : Schedules} {p : Nat} {T R : Trials}

theorem joint_mid (r u v w : Vec) (τ : Schedules) (p : Nat) (T R : Trials)
    (x y z t i j k l : Vec) :
    2*jointEntry r u v w τ p T R (mid x i) (mid y j) (mid z k) (mid t l) ≤
      jointEntry r u v w τ p T R x y z t + jointEntry r u v w τ p T R i j k l := by
  unfold jointEntry
  rw [←vs_mul,←vs_add]
  apply vs_mono
  intro e he
  simp only [entry,mid_coord e he,Nat.mul_left_comm 2 (5^_),←Nat.mul_add,←skip_mul,←skip_add]
  exact skip_mono _ _ (fun _ => Nat.mul_le_mul_left _ (mid_price ..))

theorem menu_le (hx : if T = [] then x = a else x ∈ options false)
    (hy : y ∈ options false) (hz : z ∈ options false) (ht : t ∈ options false) :
    jointEntry r u v w τ p T R x y z t ≤ menu r u v w τ p T R a := by
  have h := peak_le (jointEntry r u v w τ p T R x y z) ht
  have g := Nat.le_trans h (peak_le (fun b => peak (jointEntry r u v w τ p T R x y b)) hz)
  have f := Nat.le_trans g (peak_le (fun c => peak fun b => peak (jointEntry r u v w τ p T R x c b)) hy)
  unfold menu
  dsimp only
  split <;> rename_i m
  · rw [if_pos m] at hx
    subst x
    exact f
  rw [if_neg m] at hx
  exact Nat.le_trans f (peak_le (fun d => peak fun c => peak fun b =>
    peak (jointEntry r u v w τ p T R d c b)) hx)

theorem mid_self (x : Vec) : mid x x = x := by
  have e (n : Nat) : avg n n = n := by unfold avg; omega
  cases x; simp [mid,e]

theorem menu_bound {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (d : Nat) (eq : T = [] → d = p) :
    jointEntry r u v w τ p T R (allocate F G d) (allocate F G (d*7)) (allocate F G (d*11))
      (allocate F G (d*77)) ≤ menu r u v w τ p T R (allocate F G p) := by
  let sel (J : Choice) := if T = [] then allocate F G p else J d
  have m (J : Choice) (h : Allowed false J) :=
    menu_le (r := r) (u := u) (v := v) (w := w) (τ := τ) (p := p) (T := T) (R := R)
      (a := allocate F G p) (x := sel J) (by unfold sel; split; rfl; exact h d)
      (h (d*7)) (h (d*11)) (h (d*77))
  have e : mid (sel F) (sel G) = allocate F G d := by
    unfold sel
    split
    · next h => rw [mid_self,eq h]
    rfl
  have l := Nat.le_trans (joint_mid r u v w τ p T R (sel F) _ _ _ (sel G) _ _ _)
    (Nat.add_le_add (m F hf) (m G hg))
  rw [e,←Nat.two_mul] at l
  exact Nat.le_of_mul_le_mul_left l (by decide)

end NDCSGeneral.Q3.Pure
