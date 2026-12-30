import NDCSGeneral.Q3.Cubic

namespace NDCSGeneral.Q3.DP
open Sieve

abbrev Test := List Nat → Nat

/-- Unnormalised law on histories. Both past and successes are newest first. -/
def mass (τ : Nat → Nat) : List Nat → Test → Nat
  | [], f => f []
  | p::P, f => mass τ P (fun S => 2*f (p::S) + (2*p-τ p-2)*f S)

variable {τ : Nat → Nat} {P : List Nat} {p q j k : Nat}

theorem linear (a b : Nat) (f g : Test) :
    mass τ P (fun S => a*f S + b*g S) = a*mass τ P f + b*mass τ P g := by
  induction P generalizing f g with
  | nil => rfl
  | cons p P ih =>
    simp only [mass]
    rw [← ih]
    congr 1
    funext S
    grind

theorem plus (f g : Test) :
    mass τ P (fun S => f S + g S) = mass τ P f + mass τ P g := by
  simpa using linear (τ := τ) (P := P) 1 1 f g

theorem scale (a : Nat) (f : Test) :
    mass τ P (fun S => a*f S) = a*mass τ P f := by
  simpa using linear (τ := τ) (P := P) a 0 f f

theorem zero_mass : mass τ P (fun _ => 0) = 0 := by
  simpa using scale (τ := τ) (P := P) 0 (fun _ => 1)

theorem extend (f : Test) :
    mass τ (p::P) f = 2*mass τ P (fun S => f (p::S)) + (2*p-τ p-2)*mass τ P f :=
  linear 2 _ _ _

theorem mono {f g : Test} (h : ∀ S, S.Sublist P → f S ≤ g S) :
    mass τ P f ≤ mass τ P g := by
  induction P generalizing f g with
  | nil => exact h [] (.slnil)
  | cons p P ih =>
    apply ih
    intro S hs
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _ (hs.cons_cons p)))
      (Nat.mul_le_mul_left _ (h _ (hs.cons p)))

theorem agree {f g : Test} (h : ∀ S, S.Sublist P → f S = g S) :
    mass τ P f = mass τ P g :=
  Nat.le_antisymm (mono fun S hs => Nat.le_of_eq (h S hs)) (mono fun S hs => Nat.le_of_eq (h S hs).symm)

theorem normal (v : valid τ P) (a : Nat) :
    mass τ P (fun _ => a) = den τ P * a := by
  induction P with
  | nil => simp [mass,den]
  | cons p P ih =>
    have h := v p (by simp)
    rw [extend,ih (fun q e => v q (List.mem_cons_of_mem _ e)),← Nat.add_mul,
      show 2+(2*p-τ p-2) = 2*p-τ p by omega,den,Nat.mul_assoc]

def low (τ : Nat → Nat) (P : List Nat) (j : Nat) :=
  mass τ P (fun S => if S.length = j then 1 else 0)

def marked (τ : Nat → Nat) (P : List Nat) (q j : Nat) :=
  mass τ P (fun S => if S.length = j ∧ q ∈ S then 1 else 0)

def prev (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => f j

theorem count_law :
    low τ (p::P) j = 2*prev (low τ P) j + (2*p-τ p-2)*low τ P j := by
  cases j <;> simp [low,extend,prev,zero_mass]

theorem marked_law (ne : q ≠ p) :
    marked τ (p::P) q j =
      2*prev (marked τ P q) j + (2*p-τ p-2)*marked τ P q j := by
  cases j <;> simp [marked,extend,prev,ne,zero_mass]

theorem absent (h : q ∉ P) : marked τ P q j = 0 := by
  unfold marked
  rw [← zero_mass (τ := τ) (P := P)]
  apply agree
  intro S hs
  simp [show q ∉ S from fun g => h (hs.subset g),zero_mass]

theorem forced (h : p ∉ P) :
    marked τ (p::P) p j = 2*prev (low τ P) j := by
  have e := absent (τ := τ) (j := j) h
  unfold marked at e ⊢
  rw [extend,e,Nat.mul_zero,Nat.add_zero]
  cases j <;> simp [low,prev,zero_mass]

def overflow (τ : Nat → Nat) (P : List Nat) (k : Nat) :=
  mass τ P (fun S => if k < S.length then 2^S.length else 0)

def moment (τ : Nat → Nat) (P : List Nat) :=
  mass τ P (fun S => (2^S.length)^3)

/-- k is the last retained index. The omitted mass is weighted by 2^J. -/
theorem overflow_law (hd : 2 ≤ 2*p-τ p) :
    overflow τ (p::P) k =
      (2*p-τ p+2)*overflow τ P k + (2*2^(k+1))*low τ P k := by
  unfold overflow low
  rw [mass,← linear]
  congr 1
  funext S
  dsimp only
  rw [List.length_cons]
  rcases Nat.lt_trichotomy S.length k with h|h|h
  · simp [show ¬ k < S.length+1 by omega,show ¬ k < S.length by omega,Nat.ne_of_lt h]
  · simp [h]
  simp only [if_pos (show k < S.length+1 by omega),if_pos h,if_neg (Nat.ne_of_gt h),
    Nat.pow_succ 2 S.length]
  rw [show 2*p-τ p+2 = (2*p-τ p-2)+4 by omega]
  grind

theorem moment_law (hd : 2 ≤ 2*p-τ p) :
    moment τ (p::P) = (2*p-τ p+14)*moment τ P := by
  unfold moment
  rw [mass,← scale]
  congr 1
  funext S
  rw [List.length_cons,Nat.pow_succ 2 S.length,Nat.mul_comm _ 2]
  exact Tail.cubic_step _ _ hd

end NDCSGeneral.Q3.DP
