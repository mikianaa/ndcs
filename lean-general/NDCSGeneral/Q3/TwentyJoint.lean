import NDCSGeneral.Q3.TwentyTest

namespace NDCSGeneral.Q3.Twenty
open Grid Pure

def whole (r u v w X Y Z T : Vec) (f : Nat → Nat) :=
  vs w fun e => Pure.bill (e r) (11-e u) (e v) f (e X) (e Y) (e Z) (e T)

theorem vs_mono {f g : Coord → Nat} {w : Vec}
    (h : ∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], f e ≤ g e) : vs w f ≤ vs w g :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (h _ (by simp))) (Nat.mul_le_mul_left _ (h _ (by simp))))
    (Nat.mul_le_mul_left _ (h _ (by simp)))) (Nat.mul_le_mul_left _ (h _ (by simp)))

theorem vs_add (w : Vec) (f g : Coord → Nat) :
    vs w (fun e => f e + g e) = vs w f + vs w g := by
  simp only [vs,Nat.mul_add]; omega

theorem vs_mul (w : Vec) (a : Nat) (f : Coord → Nat) :
    vs w (fun e => a*f e) = a*vs w f := by
  simp only [vs,Nat.mul_add,Nat.mul_left_comm a]

theorem whole_linear (r u v w X Y Z T : Vec) (f g : Nat → Nat) (a b : Nat) :
    whole r u v w X Y Z T (fun n => a*f n + b*g n) =
      a*whole r u v w X Y Z T f + b*whole r u v w X Y Z T g := by
  unfold whole
  rw [←vs_mul,←vs_mul,←vs_add]
  congr 1; funext e
  unfold Pure.bill pool
  grind

theorem middle_bill (r m v k x y z t a b c d : Nat) :
    2*Pure.bill r m v (knot k) (avg x a) (avg y b) (avg z c) (avg t d) ≤
      Pure.bill r m v (knot k) x y z t + Pure.bill r m v (knot k) a b c d := by
  have e (p i j : Nat) (h : 2*p ≤ i+j) : 2*knot k p ≤ knot k i + knot k j := by
    unfold knot; omega
  have h := Nat.mul_le_mul_left ((r-1)*(m-1)-v) (e (avg x a) x a (by unfold avg; omega))
  have l := Nat.mul_le_mul_left (m-1) (e (avg x a+avg y b) (x+y) (a+b) (by unfold avg; omega))
  have n := Nat.mul_le_mul_left (r-1) (e (avg x a+avg z c) (x+z) (a+c) (by unfold avg; omega))
  have q := e (avg x a+avg y b+avg z c+avg t d) (x+y+z+t) (a+b+c+d) (by unfold avg; omega)
  simp only [Pure.bill,pool,Nat.mul_add,Nat.mul_left_comm _ 2] at h l n ⊢
  omega

theorem mid_coord (e : Coord) (m : e ∈ [Vec.a,Vec.b,Vec.c,Vec.d]) (X Y : Vec) :
    e (mid X Y) = avg (e X) (e Y) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> rfl

theorem middle_whole (r u v w X Y Z T A B C D : Vec) (k : Nat) :
    2*whole r u v w (mid X A) (mid Y B) (mid Z C) (mid T D) (knot k) ≤
      whole r u v w X Y Z T (knot k) + whole r u v w A B C D (knot k) := by
  unfold whole
  rw [←vs_mul,←vs_add]
  apply vs_mono
  intro e m
  simp only [mid_coord e m]
  exact middle_bill ..

theorem peak_le (f : Vec → Nat) {Y : Vec} (h : Y ∈ options false) : f Y ≤ peak f := by
  suffices ∀ L : List Nat, ∀ a, (f Y ∈ L ∨ f Y ≤ a) → f Y ≤ L.foldl max a from
    this _ _ (.inl (List.mem_map.mpr ⟨Y,h,rfl⟩))
  intro L
  induction L with
  | nil => simp
  | cons b L ih =>
    intro a m
    rw [List.foldl_cons]; apply ih
    simp only [List.mem_cons] at m
    grind

theorem bound4 (r u v w X Y Z T : Vec) (k : Nat)
    (one : ∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], 1 ≤ e v)
    (hy : Y ∈ options false) (hz : Z ∈ options false) (ht : T ∈ options false) :
    whole r u v w X Y Z T (knot k) ≤ limitAt r u w X k := by
  let g := fun e : Coord => knot k (e X + e Y + e Z + e T)
  have t : vs w g ≤ peak (withT w X k) := by
    have s : 3*vs w g ≤ withT w X k Y + withT w X k Z + withT w X k T := by
      unfold withT
      rw [←vs_mul,←vs_add,←vs_add]
      apply vs_mono
      intro e _
      unfold g knot; omega
    have := peak_le (withT w X k) hy
    have := peak_le (withT w X k) hz
    have := peak_le (withT w X k) ht
    omega
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl (base r u w X k)) (peak_le (withY u w X k) hy))
    (peak_le (withZ r w X k) hz)) t)
  unfold base withY withZ
  rw [←vs_add,←vs_add,←vs_add]
  apply vs_mono
  intro e m
  have := one e m
  simp only [Pure.bill,pool,show 11-e u-1 = 10-e u by omega]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left this _)) (Nat.le_refl _))
    (Nat.le_refl _)) (Nat.le_refl _)
end NDCSGeneral.Q3.Twenty
