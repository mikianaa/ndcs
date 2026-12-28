import NDCSGeneral.Q3.RetainedCover

namespace NDCSGeneral.Q3.Pure
open Three

variable {τ v w : Nat → Nat} {S X : List Nat} {p d : Nat}

def sift (τ : Nat → Nat) (F : Score) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p::X, j, d =>
    F p j (d*p) * baseDen τ X + 5*sift τ F X (j+1) (d*p) +
    5*sift τ F X (j+1) d + (10*p-τ p-10)*sift τ F X j d

def rates (τ w : Nat → Nat) (p j n : Nat) := 10*(2^j*w n)-τ p

theorem rates_price (τ w : Nat → Nat) (p : Nat) (S : List Nat) :
    2^S.length * (10*capacity w S p-τ p) ≤ capacity (rates τ w p S.length) S p := by
  have z := cap_positive (fun n => 2^S.length*(10*w n)) (rates τ w p S.length) S p
    (τ p) (by intro n; simp only [rates]; rw [Nat.mul_left_comm]; omega)
  rw [cap_mul,cap_mul] at z
  rw [Nat.mul_sub]
  omega

theorem sift_cap (F : Score) (X S : List Nat) (p : Nat) :
    capacity (sift τ F (p::X) S.length) S 1 =
      capacity (F p S.length) S p * baseDen τ X +
      5*capacity (sift τ F X (p::S).length) (p::S) 1 +
      (10*p-τ p-10)*capacity (sift τ F X S.length) S 1 := by
  rw [show sift τ F (p::X) S.length = fun n => F p S.length (n*p)*baseDen τ X +
      5*sift τ F X (S.length+1) (n*p) + 5*sift τ F X (S.length+1) n +
      (10*p-τ p-10)*sift τ F X S.length n by funext; rw [sift]]
  simp only [Nat.mul_comm _ (baseDen τ X),cap_add,cap_mul,cap_shift,Nat.one_mul,List.length_cons]
  rw [capacity,Nat.one_mul]
  omega

/-- Discrete Jensen transfer with no choice of allocation after observing j. -/
theorem sift_jensen (τ w : Nat → Nat) (X S : List Nat) :
    2^S.length*envel τ w X S ≤ capacity (sift τ (rates τ w) X S.length) S 1 := by
  induction X generalizing S with
  | nil => simp [envel]
  | cons p X ih =>
    rw [sift_cap,envel,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,
      ←Nat.mul_assoc (2^S.length) 10,Nat.mul_left_comm (2^S.length) (10*p-τ p-10)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (rates_price ..))
      (by have t := Nat.mul_le_mul_left 5 (ih (p::S)); simp only [List.length_cons,Nat.pow_succ] at t; grind))
      (Nat.mul_le_mul_left _ (ih S))

theorem sift_initial (τ w : Nat → Nat) (X : List Nat) :
    envel τ w X [] ≤ sift τ (rates τ w) X 0 1 := by
  simpa only [List.length_nil,Nat.pow_zero,Nat.one_mul,capacity] using sift_jensen τ w X []

theorem sift_linear (F G : Score) (a b : Nat) (X : List Nat) (j d : Nat) :
    sift τ (fun p i n => a*F p i n+b*G p i n) X j d =
      a*sift τ F X j d + b*sift τ G X j d := by
  induction X generalizing j d with
  | nil => simp [sift]
  | cons p X ih =>
    simp only [sift,ih]
    grind

end NDCSGeneral.Q3.Pure
