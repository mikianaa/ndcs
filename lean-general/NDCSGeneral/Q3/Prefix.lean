import NDCSGeneral.Q3.Round

namespace NDCSGeneral.Q3.DP
open Sieve

variable {τ w : Nat → Nat} {P X Y : List Nat} {k W c p : Nat}

def dot (g : Nat → Nat) (L : List Nat) : Nat → Nat
  | 0 => 0
  | j+1 => dot g L j + g j * read L j

theorem truncation (g : Nat → Nat) (n : Nat) {L : List Nat}
    (h : ∀ j, j < n → W*low τ P j ≤ den τ P*read L j) :
    W*mass τ P (fun S => if S.length < n then g S.length else 0) ≤ den τ P*dot g L n := by
  induction n with
  | zero => simp [zero_mass,dot]
  | succ n ih =>
    have e : (fun S : List Nat => if S.length < n+1 then g S.length else 0) =
        fun S => (if S.length < n then g S.length else 0) +
          g n * (if S.length = n then 1 else 0) := by
      funext S
      rcases Nat.lt_trichotomy S.length n with h|h|h
      · simp [h,Nat.ne_of_lt h,show S.length < n+1 by omega]
      · simp [h]
      simp [show ¬ S.length < n+1 by omega,show ¬ S.length < n by omega,Nat.ne_of_gt h]
    rw [e,plus,scale,dot,Nat.mul_add,Nat.mul_add]
    refine Nat.add_le_add (ih fun j hj => h _ (by omega)) ?_
    rw [Nat.mul_left_comm W,Nat.mul_left_comm (den τ P)]
    exact Nat.mul_le_mul_left _ (h n (by omega))

def fee (k c d : Nat) (g : Nat → Nat) (s : State) :=
  up (dot g s.law (k+1) + 2*c*s.bucket) d

theorem fee_bound {s : State} (h : Bounds τ P W k s) (g : Nat → Nat)
    (hg : ∀ j, k < j → g j ≤ 2*c*2^j) {d : Nat} (hd : 0 < d) :
    W*mass τ P (fun S => g S.length) ≤ den τ P*d*fee k c d g s := by
  have m : mass τ P (fun S => g S.length) ≤
      mass τ P (fun S => (if S.length < k+1 then g S.length else 0) +
        2*c*(if k < S.length then 2^S.length else 0)) := by
    apply mono
    intro S _
    by_cases he : k < S.length
    · simpa [he,show ¬ S.length < k+1 by omega] using hg _ he
    simp [he,show S.length < k+1 by omega]
  rw [plus,scale] at m
  apply Nat.le_trans (Nat.mul_le_mul_left W m)
  rw [Nat.mul_add,Nat.mul_left_comm W (2*c)]
  apply Nat.le_trans (Nat.add_le_add (truncation g (k+1) (fun j e => h.law.2 j (by omega)))
    (Nat.mul_le_mul_left (2*c) h.bucket))
  rw [Nat.mul_left_comm (2*c),← Nat.mul_add,Nat.mul_assoc (den τ P) d]
  exact Nat.mul_le_mul_left _ (ceiling _ _ hd)

def bill (τ : Nat → Nat) (f : Nat → Test) : List Nat → Test
  | [], _ => 0
  | p::qs, S => f p S * den τ qs + (2*bill τ f qs (p::S) + (2*p-τ p-2)*bill τ f qs S)

theorem den_append (X Y : List Nat) : den τ (X ++ Y) = den τ X * den τ Y := by
  induction X <;> simp [den, *,Nat.mul_assoc]

theorem valid_cons (v : valid τ (p::X)) : valid τ X :=
  fun _ e => v _ (List.mem_cons_of_mem p e)

theorem den_pos (v : valid τ X) : 0 < den τ X := by
  induction X with
  | nil => exact Nat.zero_lt_one
  | cons p X ih =>
    have := v p (by simp)
    exact Nat.mul_pos (by omega : 0 < 2*p-τ p) (ih (valid_cons v))

theorem bill_step (f : Nat → Test) :
    mass τ P (bill τ f (p::X)) =
      den τ X * mass τ P (f p) + mass τ (p::P) (bill τ f X) := by
  rw [← scale,mass,← plus]
  apply agree
  intro S _
  rw [bill,Nat.mul_comm (f p S)]

/-- Exact split. The tail starts from the full prefix success law. -/
theorem split (X Y P : List Nat) :
    mass τ P (envelope τ w (X++Y)) =
      den τ Y * mass τ P (envelope τ w X) +
      mass τ (X.reverse ++ P) (envelope τ w Y) := by
  induction X generalizing P with
  | nil =>
    have e : envelope τ w [] = fun _ => 0 := by funext S; rfl
    simp [e,zero_mass]
  | cons p X ih =>
    have e (Z : List Nat) : mass τ P (envelope τ w (p::Z)) =
        den τ Z * mass τ P (fun S => 2*capacity w S p-τ p) +
        mass τ (p::P) (envelope τ w Z) := by
      rw [← scale,mass,← plus]
      apply agree
      intro S _
      rw [envelope,Nat.add_assoc,Nat.mul_comm (2*capacity w S p-τ p)]
    rw [List.cons_append,e,e,ih,den_append,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    grind

def run (τ : Nat → Nat) (g : Nat → Nat → Nat) (k c : Nat) :
    List Nat → State → Nat × State
  | [], s => (0,s)
  | p::X, s =>
    let d := 2*p-τ p
    let z := run τ g k c X (step k d s)
    (fee k c d (g p) s + z.1,z.2)

def byCount (g : Nat → Nat → Nat) (p : Nat) (S : List Nat) := g p S.length

theorem prefix_bound {s : State} (h : Bounds τ P W k s) (v : valid τ X)
    {g : Nat → Nat → Nat} (hg : ∀ p ∈ X, ∀ j, k < j → g p j ≤ 2*c*2^j) :
    W*mass τ P (bill τ (byCount g) X) ≤ den τ P*den τ X*(run τ g k c X s).1 ∧
    Bounds τ (X.reverse ++ P) W k (run τ g k c X s).2 := by
  induction X generalizing s P with
  | nil =>
    have e : bill τ (byCount g) [] = fun _ => 0 := by funext S; rfl
    simp [e,zero_mass,run,h]
  | cons p X ih =>
    have hd : 2 ≤ 2*p-τ p := by have := v p (by simp); omega
    obtain ⟨r,b⟩ := ih (advance h hd) (valid_cons v)
      (fun q e => hg q (List.mem_cons_of_mem _ e))
    refine ⟨?_,by simpa only [run,List.reverse_cons,List.append_assoc,List.singleton_append] using b⟩
    have a := fee_bound h (g p) (hg p (by simp)) (by omega : 0 < 2*p-τ p)
    rw [bill_step,Nat.mul_add,Nat.mul_left_comm W]
    rw [den] at r
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (den τ X) a) r)
    simp only [run,den,Nat.mul_add]
    exact Nat.le_of_eq (by ac_rfl)

end NDCSGeneral.Q3.DP
