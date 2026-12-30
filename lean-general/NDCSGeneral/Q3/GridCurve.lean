import NDCSGeneral.Q3.GridTotal

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail

abbrev Curve := List (Nat × Nat)

def curve : Curve → (Nat → Nat) → Nat
  | [], _ => 0
  | (k,a)::L, f => a*f k + curve L f

def hinge (e t k : Nat) := e*k-t
def knot (l x : Nat) := x-l
def scaleAt (p j : Nat) := hinge (2*2^j) (plan p)
def price (C : Curve) (p j : Nat) := curve C (scaleAt p j)
def moment3 (C : Curve) := curve C (fun k => k^3)

theorem interpolated (e t : Nat) (he : 0 < e) (x : Nat) :
    hinge e t x = (e-t%e)*knot (t/e) x + t%e*knot (t/e+1) x := by
  have a := Nat.div_add_mod t e
  have b := Nat.mod_lt t he
  unfold knot hinge
  by_cases l : x ≤ t/e
  · have := Nat.mul_le_mul_left e l
    rw [Nat.sub_eq_zero_of_le l,Nat.sub_eq_zero_of_le (show x ≤ t/e+1 by omega)]
    simp only [Nat.mul_zero]; omega
  have h : x-t/e = (x-(t/e+1))+1 := by omega
  have z : (e-t%e)*(x-t/e)+t%e*(x-(t/e+1))+t = e*x := by
    have z1 := congrArg (fun u => u*(x-t/e)) (Nat.sub_add_cancel (Nat.le_of_lt b))
    have z2 := congrArg (fun u => t%e*u) h
    have z3 := congrArg (fun u => e*u) (show t/e + (x-t/e) = x from Nat.add_sub_of_le (by omega))
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at z1 z2 z3
    omega
  omega

theorem curve_linear (C : Curve) (f g : Nat → Nat) (a b : Nat) :
    curve C (fun k => a*f k+b*g k) = a*curve C f+b*curve C g := by
  induction C with
  | nil => simp [curve]
  | cons x C ih =>
    obtain ⟨k,w⟩ := x
    rw [curve,curve,curve,ih]; grind

def Fits (C : Curve) (U : List Nat) := ∀ l, curve C (knot l) = read U l

theorem correct_price {C : Curve} {U : List Nat} (h : Fits C U) : price C = tariff U := by
  funext p j
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-plan p%e)*knot (plan p/e) x +
      plan p%e*knot (plan p/e+1) x := funext (interpolated e (plan p) he)
  rw [price,eq,curve_linear,h,h]; rfl

theorem continuation_price (C : Curve) (X Y : Trials) (v : valid plan X)
    (tail : Limit plan Y weight (rate 0)) :
    weight*thin plan (fun p j _ => price C p j) (X++Y) 0 1 ≤
    (weight*thin plan (fun p j _ => price C p j) X 0 1 + rate 0*moment3 C*growth plan X)*den plan Y := by
  induction C with
  | nil =>
    have z (L : Trials) : thin plan (fun p j _ => price [] p j) L 0 1 = 0 := by
      have e := thin_linear (τ := plan) (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 L 0 1
      simp only [Nat.zero_mul,Nat.add_zero] at e
      exact e
    rw [z,Nat.mul_zero]; exact Nat.zero_le _
  | cons x C ih =>
    obtain ⟨k,a⟩ := x
    have h := thin_append (w := fun _ => k) v tail (fun _ => Nat.le_refl _) [] 1
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
    have eq (L : Trials) : thin plan (fun p j _ => price ((k,a)::C) p j) L 0 1 =
        a*thin plan (scaled plan (fun _ => k)) L 0 1 +
        thin plan (fun p j _ => price C p j) L 0 1 := by
      have e := thin_linear (τ := plan) (scaled plan (fun _ => k)) (fun p j _ => price C p j) a 1 L 0 1
      simp only [Nat.one_mul,price,curve,scaled,scaleAt,hinge,Nat.mul_assoc] at e ⊢
      exact e
    rw [eq,eq,Nat.mul_add,Nat.mul_left_comm weight a]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h) ih)
    rw [show moment3 ((k,a)::C) = a*k^3+moment3 C by rfl]
    exact Nat.le_of_eq (by grind)

end NDCSGeneral.Q3.Grid
