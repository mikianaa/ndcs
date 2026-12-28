import NDCSGeneral.Q3.FiveResult

namespace NDCSGeneral.Q3.Three
open Sieve DP

variable {τ v w : Nat → Nat} {S X : List Nat} {p d : Nat}

def bundle (w : Nat → Nat) (d : Nat) := w d + w (d*7)

theorem bundle_cap (w : Nat → Nat) (S : List Nat) (d : Nat) :
    capacity w (S++[7]) d = capacity (bundle w) S d := by
  induction S generalizing d with
  | nil => rfl
  | cons p S ih => simp only [List.cons_append,capacity,ih]

theorem bundle_price (w τ : Nat → Nat) (X S : List Nat) :
    envelope τ w X (S++[7]) = envelope τ (bundle w) X S := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih =>
    rw [envelope,envelope,bundle_cap,←List.cons_append,ih,ih]

abbrev Score := Nat → Nat → Nat → Nat

/-- A success splits into a selected and an omitted trial of unit weight.
j counts both kinds. d contains only selected primes. -/
def thin (τ : Nat → Nat) (F : Score) : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p::X, j, d =>
    F p j (d*p) * den τ X + thin τ F X (j+1) (d*p) +
    thin τ F X (j+1) d + (2*p-τ p-2)*thin τ F X j d

def scaled (τ w : Nat → Nat) (p j n : Nat) := 2*(2^j*w n)-τ p

theorem cap_add (v w : Nat → Nat) (S : List Nat) (d : Nat) :
    capacity (fun n => v n+w n) S d = capacity v S d + capacity w S d := by
  induction S generalizing d with
  | nil => rfl
  | cons p S ih => simp only [capacity,ih]; omega

theorem cap_mul (v : Nat → Nat) (S : List Nat) (d k : Nat) :
    capacity (fun n => k*v n) S d = k*capacity v S d := by
  induction S generalizing d <;> simp [capacity, *,Nat.mul_add]

theorem cap_shift (v : Nat → Nat) (S : List Nat) (d p : Nat) :
    capacity (fun n => v (n*p)) S d = capacity v S (d*p) := by
  induction S generalizing d with
  | nil => rfl
  | cons r S ih =>
    rw [capacity,capacity,ih,ih,show d*r*p=d*p*r by ac_rfl]

theorem cap_positive (v w : Nat → Nat) (S : List Nat) (d : Nat) (t : Nat)
    (e : ∀ n, v n ≤ w n + t) : capacity v S d ≤ capacity w S d + 2^S.length*t := by
  induction S generalizing d with
  | nil => simpa [capacity] using e d
  | cons p S ih =>
    rw [capacity,capacity,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^S.length),Nat.mul_assoc]
    have := ih d
    have := ih (d*p)
    omega

theorem scaled_price (τ w : Nat → Nat) (p : Nat) (S : List Nat) :
    2^S.length * (2*capacity w S p-τ p) ≤ capacity (scaled τ w p S.length) S p := by
  have z := cap_positive (fun n => 2^S.length*(2*w n)) (scaled τ w p S.length) S p
    (τ p) (by intro n; simp only [scaled]; rw [Nat.mul_left_comm]; omega)
  rw [cap_mul,cap_mul] at z
  rw [Nat.mul_sub]
  omega

theorem thin_cap (F : Score) (X S : List Nat) (p : Nat) :
    capacity (thin τ F (p::X) S.length) S 1 =
      capacity (F p S.length) S p * den τ X +
      capacity (thin τ F X (p::S).length) (p::S) 1 +
      (2*p-τ p-2)*capacity (thin τ F X S.length) S 1 := by
  rw [show thin τ F (p::X) S.length = fun n => F p S.length (n*p)*den τ X +
      thin τ F X (S.length+1) (n*p) + thin τ F X (S.length+1) n +
      (2*p-τ p-2)*thin τ F X S.length n by funext; rw [thin]]
  simp only [Nat.mul_comm _ (den τ X),cap_add,cap_mul,cap_shift,Nat.one_mul,List.length_cons]
  rw [capacity,Nat.one_mul]
  omega

/-- Discrete Jensen transfer with no choice of allocation after observing j. -/
theorem thinning (τ w : Nat → Nat) (X S : List Nat) :
    2^S.length*envelope τ w X S ≤ capacity (thin τ (scaled τ w) X S.length) S 1 := by
  induction X generalizing S with
  | nil => simp [envelope]
  | cons p X ih =>
    rw [thin_cap,envelope,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,
      ←Nat.mul_assoc (2^S.length) 2,Nat.mul_left_comm (2^S.length) (2*p-τ p-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (scaled_price ..))
      (by simpa only [List.length_cons,Nat.pow_succ] using ih (p::S)))
      (Nat.mul_le_mul_left _ (ih S))

theorem thin_initial (τ w : Nat → Nat) (X : List Nat) :
    envelope τ w X [] ≤ thin τ (scaled τ w) X 0 1 := by
  simpa only [List.length_nil,Nat.pow_zero,Nat.one_mul,capacity] using thinning τ w X []

theorem thin_linear (F G : Score) (a b : Nat) (X : List Nat) (j d : Nat) :
    thin τ (fun p i n => a*F p i n+b*G p i n) X j d =
      a*thin τ F X j d + b*thin τ G X j d := by
  induction X generalizing j d with
  | nil => simp [thin]
  | cons p X ih =>
    simp only [thin,ih]
    grind

end NDCSGeneral.Q3.Three
