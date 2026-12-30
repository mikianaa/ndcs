import NDCSGeneral.Q3.AfterShapes
import NDCSGeneral.Q3.AfterPeak

namespace NDCSGeneral.Q3.After
open DP Three Grid Twenty Pure Sieve

def contribution (r u v w : Vec) (τ : Schedules) (T R : Trials)
    (g : ShapeFn) (X Y Z S : Vec) :=
  vs w fun e => 5^T.length * skipLaw (τ e) R fun i =>
    Pure.bill (e r) (11-e u) (e v) (fun x => g (2^(T.length+i)*x)) (e X) (e Y) (e Z) (e S)

def chargeAt (r w : Vec) (F G : Choice) (τ : Schedules) (H : Trials) : LinearBill := fun n g =>
  subsets H fun T R =>
    let d := n*factors id T
    contribution r (allocate F G 11) (allocate F G 77) w τ T R g
      (allocate F G d) (allocate F G (d*7)) (allocate F G (d*11)) (allocate F G (d*77))

theorem law_eq (r w : Vec) (F G : Choice) (τ : Schedules) (H : Trials) (p j n : Nat) :
    later r w F G τ H p j n = chargeAt r w F G τ H n (scaleAt p j) := by
  simp only [later,chargeAt,contribution,vs,select10,←subsets_mul,←subsets_add,
    scaleAt,Pure.bill, Pure.pool,Grid.hinge,Nat.pow_add,Nat.mul_assoc,allocate,mid,midway]

theorem skip_range (τ : Nat → Nat) (R : Trials) {f g : ShapeFn}
    (h : ∀ i, i ≤ R.length → f i ≤ g i) : skipLaw τ R f ≤ skipLaw τ R g := by
  induction R generalizing f g with
  | nil => exact h 0 (Nat.le_refl _)
  | cons p R ih =>
    rw [skipLaw,skipLaw]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun i l => h _ (Nat.succ_le_succ l))))
      (Nat.mul_le_mul_left _ (ih (fun i l => h i (Nat.le_succ_of_le l))))

theorem small_coord {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (e : Coord) (he : e ∈ coords) (d : Nat) : e (allocate F G d) ≤ 5 :=
  (tiny e he (hf d) (hg d)).2

theorem charge_positive {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (r w : Vec) (τ : Schedules) (H : Trials) :
    Positive (chargeAt r w F G τ H) (20*2^H.length) := by
  constructor
  · intro n f g
    simp only [chargeAt,contribution,←subsets_add,←vs_add,←Nat.mul_add,←skip_add]
    congr 1; funext T R
    unfold vs
    have plus (a b c x y z t : Nat) (f g : ShapeFn) :
        Pure.bill a b c (fun j => f j+g j) x y z t =
          Pure.bill a b c f x y z t + Pure.bill a b c g x y z t := by
      simp only [Pure.bill,Pure.pool,Nat.mul_add]; omega
    simp only [plus]
  · intro n k f
    have mul (a b c x y z t : Nat) (g : ShapeFn) :
        Pure.bill a b c (fun j => k*g j) x y z t = k * Pure.bill a b c g x y z t := by
      simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.mul_left_comm k]
    simp only [chargeAt,contribution,mul,skip_mul,Nat.mul_left_comm (5^_) k,vs_mul,subsets_mul]
  intro n f g fg
  apply subsets_mono
  intro T R m
  apply vs_mono
  intro e he
  apply Nat.mul_le_mul_left
  apply skip_range
  intro i hi
  have h := m.length_eq
  rw [List.length_append] at h
  have bound (x : Nat) (hx : x ≤ 20) : f (2^(T.length+i)*x) ≤ g (2^(T.length+i)*x) := by
    apply fg
    rw [Nat.mul_comm 20]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hx
  let d := n*factors id T
  have sm := small_coord hf hg e he
  have := sm d; have := sm (d*7); have := sm (d*11); have := sm (d*77)
  unfold d at *
  unfold Pure.bill Pure.pool
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (bound _ (by omega))) (Nat.mul_le_mul_left _ (bound _ (by omega))))
    (Nat.mul_le_mul_left _ (bound _ (by omega)))) (bound _ (by omega))

def ConvexShape (g : ShapeFn) := ∀ x y z, 2*x ≤ y+z → 2*g x ≤ g y+g z

theorem join_mid (r u v w : Vec) (τ : Schedules) (T R : Trials)
    {g : ShapeFn} (cv : ConvexShape g) (X Y Z S A B C D : Vec) :
    2*contribution r u v w τ T R g (mid X A) (mid Y B) (mid Z C) (mid S D) ≤
    contribution r u v w τ T R g X Y Z S + contribution r u v w τ T R g A B C D := by
  unfold contribution
  rw [←vs_mul,←vs_add]
  apply vs_mono
  intro e m
  rw [Nat.mul_left_comm,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  simp only [mid_coord e m,←skip_mul,←skip_add]
  apply skip_mono
  intro i
  let c := 2^(T.length+i)
  have half (x y z : Nat) (h : 2*x ≤ y+z) : 2*g (c*x) ≤ g (c*y)+g (c*z) := by
    apply cv
    rw [Nat.mul_left_comm,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ h
  generalize e X = x, e Y = y, e Z = z, e S = t, e A = a, e B = b, e C = d, e D = k
  have h := Nat.mul_le_mul_left ((e r-1)*(11-e u-1)-e v) (half (avg x a) x a (by unfold avg; omega))
  have j := Nat.mul_le_mul_left (11-e u-1)
    (half (avg x a+avg y b) (x+y) (a+b) (by unfold avg; omega))
  have l := Nat.mul_le_mul_left (e r-1)
    (half (avg x a+avg z d) (x+z) (a+d) (by unfold avg; omega))
  have p := half (avg x a+avg y b+avg z d+avg t k) (x+y+z+t) (a+b+d+k) (by unfold avg; omega)
  simp only [Pure.bill,Pure.pool,c,Nat.mul_add,Nat.mul_left_comm _ 2] at h j l p ⊢
  omega

def groupPrice (r u v w : Vec) (τ : Schedules) (H : Trials) (g : ShapeFn) :=
  subsets H fun T R => peak fun X => peak fun Y => peak fun Z => peak fun S =>
    contribution r u v w τ T R g X Y Z S

theorem price_max {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (r w : Vec) (τ : Schedules) (H : Trials) {g : ShapeFn} (cv : ConvexShape g) (n : Nat) :
    chargeAt r w F G τ H n g ≤ groupPrice r (allocate F G 11) (allocate F G 77) w τ H g := by
  apply subsets_mono
  intro T R _
  let d := n*factors id T
  let p := contribution r (allocate F G 11) (allocate F G 77) w τ T R g
  have ub (J : Choice) (h : Allowed false J) :
      p (J d) (J (d*7)) (J (d*11)) (J (d*77)) ≤
      peak fun x => peak fun y => peak fun z => peak fun t => p x y z t := by
    apply Nat.le_trans (peak_le (p _ _ _) (h _))
    apply Nat.le_trans (peak_le (fun z => peak (p _ _ z)) (h _))
    apply Nat.le_trans (peak_le (fun y => peak fun z => peak (p _ y z)) (h _))
    exact peak_le (fun x => peak fun y => peak fun z => peak (p x y z)) (h _)
  have k := Nat.le_trans (join_mid _ _ _ _ _ _ _ cv _ _ _ _ _ _ _ _) (Nat.add_le_add (ub F hf) (ub G hg))
  rw [←Nat.two_mul] at k
  exact Nat.le_of_mul_le_mul_left k (by decide)

end NDCSGeneral.Q3.After
