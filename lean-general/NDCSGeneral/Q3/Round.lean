import NDCSGeneral.Q3.Laws

namespace NDCSGeneral.Q3.DP
open Sieve

def up (n d : Nat) := (n+d-1)/d

theorem ceiling (n d : Nat) (hd : 0 < d) : n ≤ d*up n d := by
  have := Nat.div_add_mod (n+d-1) d
  have := Nat.mod_lt (n+d-1) hd
  unfold up
  omega

variable {τ : Nat → Nat} {P L : List Nat} {p q k W j d a b : Nat}

/-- C z bounds W x throughout. C is the exact denominator. -/
theorem round_two {x y z u C : Nat} (h : W*x ≤ C*z) (g : W*y ≤ C*u)
    (hd : 0 < d) (a b : Nat) :
    W*(a*x+b*y) ≤ d*C*up (a*z+b*u) d := by
  rw [Nat.mul_add,Nat.mul_left_comm W a,Nat.mul_left_comm W b]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.mul_le_mul_left b g))
  rw [Nat.mul_left_comm a C,Nat.mul_left_comm b C,← Nat.mul_add,Nat.mul_comm d C,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (ceiling _ _ hd)

def read (L : List Nat) (j : Nat) := L[j]?.getD 0

def conv (d b : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | y, x::xs => up (2*y+b*x) d :: conv d b x xs

theorem conv_len (y : Nat) : (conv d b y L).length = L.length := by
  induction L generalizing y <;> simp [conv, *]

theorem conv_read (hj : j < L.length) (y : Nat) :
    read (conv d b y L) j =
      up (2*(if j = 0 then y else read L (j-1))+b*read L j) d := by
  induction L generalizing y j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change read (conv d b x xs) j = _
      rw [ih (by simpa using hj)]
      cases j <;> rfl

def Below (W C k : Nat) (f : Nat → Nat) (L : List Nat) :=
  L.length = k+1 ∧ ∀ j, j ≤ k → W*f j ≤ C*read L j

theorem convolve {C : Nat} {f : Nat → Nat} (h : Below W C k f L)
    (hd : 0 < d) (b : Nat) :
    Below W (d*C) k (fun j => 2*prev f j + b*f j) (conv d b 0 L) := by
  refine ⟨by rw [conv_len,h.1],?_⟩
  intro j hj
  rw [conv_read (by rw [h.1]; omega)]
  apply round_two _ (h.2 j hj) hd
  cases j with
  | zero => simp [prev]
  | succ j => exact h.2 _ (by omega)

theorem mark_next (h : Below W (den τ P) k (marked τ P q) L)
    (hd : 2 ≤ 2*p-τ p) (hne : q ≠ p) :
    Below W (den τ (p::P)) k (marked τ (p::P) q) (conv (2*p-τ p) (2*p-τ p-2) 0 L) := by
  have e : marked τ (p::P) q = _ := funext fun j => marked_law (τ := τ) (P := P) (j := j) hne
  rw [e,den]
  exact convolve h (by omega) _

theorem mark_start (h : Below W (den τ P) k (low τ P) L)
    (hd : 2 ≤ 2*p-τ p) (np : p ∉ P) :
    Below W (den τ (p::P)) k (marked τ (p::P) p) (conv (2*p-τ p) 0 0 L) := by
  have e : marked τ (p::P) p = _ := funext fun j => forced (τ := τ) (j := j) np
  rw [e,den]
  simpa using convolve (d := 2*p-τ p) h (by omega) 0

structure State where
  law : List Nat
  bucket : Nat
  cube : Nat

def start (W k : Nat) : State := ⟨W :: List.replicate k 0,0,W⟩

def step (k d : Nat) (s : State) : State :=
  ⟨conv d (d-2) 0 s.law,
   up ((d+2)*s.bucket + (2*2^(k+1))*read s.law k) d,
   up ((d+14)*s.cube) d⟩

structure Bounds (τ : Nat → Nat) (P : List Nat) (W k : Nat) (s : State) : Prop where
  law : Below W (den τ P) k (low τ P) s.law
  bucket : W*overflow τ P k ≤ den τ P*s.bucket
  cube : W*moment τ P ≤ den τ P*s.cube

theorem initial : Bounds τ [] W k (start W k) := by
  refine ⟨⟨by simp [start],?_⟩,by simp [overflow,mass,den,start],
    by simp [moment,mass,den,start]⟩
  intro j hj
  cases j <;> simp [low,mass,den,read,start]

theorem advance {s : State} (h : Bounds τ P W k s) (hd : 2 ≤ 2*p-τ p) :
    Bounds τ (p::P) W k (step k (2*p-τ p) s) := by
  constructor
  · rw [funext fun j => count_law (τ := τ) (P := P) (p := p) (j := j),den]
    exact convolve h.law (by omega) _
  · rw [overflow_law hd,den]
    exact round_two h.bucket (h.law.2 _ (Nat.le_refl _)) (by omega) _ _
  rw [moment_law hd,den]
  simpa [step] using round_two (d := 2*p-τ p) h.cube h.cube (by omega) (2*p-τ p+14) 0

end NDCSGeneral.Q3.DP
