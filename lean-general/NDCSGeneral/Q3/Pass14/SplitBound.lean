import NDCSGeneral.Q3.Pass14.PackedPeak
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def priceX (r u v X : Vec) (f : Fees) := solo r u v f X + block peak r u f X
def totalPrice (r u v : Vec) (f : Fees) := peak fun X => priceX r u v X f

def triplePart (f : Fees) (X Y : Vec) :=
  vs ⟨1,1,1,1⟩ fun e => f e (e X + 3*e Y)
def pairPart (b : Coord → Nat) (f : Fees) (X Y : Vec) :=
  (vs ⟨1,1,1,1⟩ fun e => 3*b e*f e (e X+e Y)) + triplePart f X Y

theorem priceX_eq (r u v X : Vec) (f : Fees) : priceX r u v X f = fourMax r u v X f := by
  simp only [priceX,block,solo,After.fourMax,Nat.add_assoc]

theorem triple_mono {f g : Fees} {a b : Nat} {X Y : Vec}
    (h : ∀ e ∈ coords, ∀ x, x ≤ 20 → a*f e x ≤ b*g e x)
    (x : X ∈ options false) (y : Y ∈ options false) :
    a*triplePart f X Y ≤ b*triplePart g X Y := by
  unfold triplePart
  rw [←vs_mul,←vs_mul]
  apply vs_mono
  intro e m
  have := coord_ok m X x
  have := coord_ok m Y y
  exact h e m _ (by omega)

theorem pair_mono {f g : Fees} {a b : Nat} {X Y : Vec}
    (h : ∀ e ∈ coords, ∀ x, x ≤ 20 → a*f e x ≤ b*g e x)
    (x : X ∈ options false) (y : Y ∈ options false) (d : Coord → Nat) :
    a*pairPart d f X Y ≤ b*pairPart d g X Y := by
  unfold pairPart
  rw [Nat.mul_add,Nat.mul_add,←vs_mul,←vs_mul]
  refine Nat.add_le_add (vs_mono ?_) (triple_mono h x y)
  intro e m
  have := coord_ok m X x
  have := coord_ok m Y y
  rw [Nat.mul_left_comm a,Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ (h e m _ (by omega))

theorem price_mono14 {f g : Fees} {a b : Nat} {X : Vec}
    (h : ∀ e ∈ coords, ∀ x, x ≤ 20 → a*f e x ≤ b*g e x)
    (x : X ∈ options false) (r u v : Vec) : a*priceX r u v X f ≤ b*priceX r u v X g := by
  unfold priceX
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.add_le_add
  · unfold solo
    rw [←vs_mul,←vs_mul]
    apply vs_mono
    intro e m
    rw [Nat.mul_left_comm a,Nat.mul_left_comm b]
    exact Nat.mul_le_mul_left _ (h e m _ (Nat.le_trans (coord_ok m X x) (by decide)))
  unfold block
  simp only [Nat.mul_add]
  simp only [←peak_scale]
  exact Nat.add_le_add (Nat.add_le_add
    (peak_order fun _ y => pair_mono h x y (fun e => 10-e u))
    (peak_order fun _ y => pair_mono h x y (fun e => e r-1)))
    (peak_order fun _ y => triple_mono h x y)

theorem mix3 (R : Curve) (d x y z t : Nat) :
    3*Deep.mixture R (d*(x+y+z+t)) ≤ Deep.mixture R (d*(x+3*y)) +
      Deep.mixture R (d*(x+3*z)) + Deep.mixture R (d*(x+3*t)) := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons v R ih =>
    obtain ⟨k,a⟩ := v
    have h := Nat.mul_le_mul_left a ((hinge_ok (fun _ => 1) (fun _ => d)
      (fun _ => k) Vec.a (by simp [coords])).2 x y z t)
    simp only [Deep.mixture,curve,knot,Nat.one_mul,Nat.mul_add,Nat.mul_left_comm 3 a] at ih h ⊢
    omega

theorem allowed_fees (w : Vec) (τ : Schedules) (T R : Trials) (g : Coord → ShapeFn)
    (conv : ∀ e ∈ coords, ConvexShape (g e))
    (tri : ∀ e ∈ coords, ∀ d x y z t, 3*g e (d*(x+y+z+t)) ≤
        g e (d*(x+3*y)) + g e (d*(x+3*z)) + g e (d*(x+3*t))) :
    LegalFees (fun e => Eleven.fee w τ T R (g e) e) := by
  intro e m
  simp only [Eleven.fee,snap_eq]
  constructor
  · intro x y z h
    rw [Nat.mul_left_comm,←Nat.mul_add]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_left_comm,←Nat.mul_add,←skip_mul,←skip_add]
    apply Nat.mul_le_mul_left
    apply skip_mono
    intro i
    apply conv e m
    rw [Nat.mul_left_comm,←Nat.mul_add]
    exact Nat.mul_le_mul_left _ h
  intro x y z t
  rw [Nat.mul_left_comm,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_left_comm,←Nat.mul_add,←Nat.mul_add,←skip_mul,←skip_add,←skip_add]
  apply Nat.mul_le_mul_left
  exact skip_mono _ _ fun _ => tri e m .. 

theorem full_value (r u v : Vec) (f : Fees) (X Y Z S : Vec) :
    3*Eleven.charge r u v f X Y Z S = total4 r u v X Y Z S f := by
  simp only [Eleven.charge,at4_eq,total4,vs,Nat.mul_add]
  omega

theorem total_bound {f : Fees} (h : LegalFees f) (r u v X : Vec) :
    3*(peak fun Y => peak fun Z => peak (Eleven.charge r u v f X Y Z)) ≤ priceX r u v X f := by
  rw [priceX_eq,←peak_scale]
  apply peak_upper; intro Y y
  rw [←peak_scale]
  apply peak_upper; intro Z z
  rw [←peak_scale]
  apply peak_upper; intro S s
  rw [full_value]
  exact upper4 h (fun _ _ => Nat.le_refl _) y z s

end NDCSGeneral.Q3.Fourteen
