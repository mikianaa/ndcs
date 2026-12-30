import NDCSGeneral.Q3.Counting

namespace NDCSGeneral.Q3.DP
open Sieve Tail

variable {τ w : Nat → Nat} {X Y : List Nat} {K J W B U V L R c : Nat}

/-- Uniform price including any incoming successes. -/
def Limit (τ : Nat → Nat) (Y : List Nat) (K J : Nat) :=
  ∀ w c, (∀ n, w n ≤ c) → ∀ S, K*envelope τ w Y S ≤ J*(c*2^S.length)^3*den τ Y

theorem append_upper (v : valid τ X) (tail : Limit τ Y K J)
    (cap : ∀ n, w n ≤ c) (S : List Nat) :
    K*envelope τ w (X++Y) S ≤
    (K*envelope τ w X S + J*(c*2^S.length)^3*growth τ X)*den τ Y := by
  induction X generalizing S with
  | nil => simpa [envelope,growth] using tail w c cap S
  | cons p X ih =>
    let d := 2*p-τ p
    have hd : 2 ≤ d := by have := v p (by simp); unfold d; omega
    have a := ih (valid_cons v) (p::S)
    have b := ih (valid_cons v) S
    rw [List.length_cons,Nat.pow_succ 2 S.length,← Nat.mul_assoc c,Nat.mul_comm _ 2] at a
    rw [List.cons_append,envelope,envelope,den_append,growth,Nat.mul_add,
      Nat.mul_add K,Nat.mul_left_comm K 2,Nat.mul_left_comm K (2*p-τ p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
      (Nat.mul_le_mul_left 2 a)) (Nat.mul_le_mul_left (d-2) b))
    have e := cubic_step d (c*2^S.length) hd
    have e' := congrArg (fun n => J*n*growth τ X*den τ Y) e
    dsimp only at e'
    unfold d at *
    grind

theorem combine (v : valid τ X) (tail : Limit τ Y K J)
    (hK : 0 < K) (hL : 0 < L) (hU : 0 < U)
    (block : ∀ w c, (∀ n, w n ≤ c) → ∀ S, L*envelope τ w X S ≤ R*(c*2^S.length)^3*growth τ X)
    (mult : U*growth τ X ≤ V*den τ X)
    (cost : V*(W*K*R+W*J*L) ≤ B*U*K*L) :
    Limit τ (X++Y) W B := by
  intro w c cap S
  let x := (c*2^S.length)^3
  have aux : L*(K*envelope τ w X S + J*x*growth τ X) ≤
      (K*R + J*L)*x*growth τ X := by
    rw [Nat.mul_add,Nat.mul_left_comm L K]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left K (block w c cap S)) (Nat.le_refl _))
    unfold x
    exact Nat.le_of_eq (by grind)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos hU hK) hL)
  rw [den_append]
  calc
    _ = W*U*(L*(K*envelope τ w (X++Y) S)) := by ac_rfl
    _ ≤ W*U*(L*((K*envelope τ w X S + J*x*growth τ X)*den τ Y)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (append_upper v tail cap S))
    _ ≤ W*U*((K*R + J*L)*x*growth τ X*den τ Y) := by
      rw [← Nat.mul_assoc L]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ aux)
    _ = (W*K*R+W*J*L)*x*den τ Y*(U*growth τ X) := by grind
    _ ≤ (W*K*R+W*J*L)*x*den τ Y*(V*den τ X) := Nat.mul_le_mul_left _ mult
    _ = V*(W*K*R+W*J*L)*(x*den τ X*den τ Y) := by ac_rfl
    _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ cost) (Nat.le_of_eq (by unfold x; ac_rfl))

theorem rescale (tail : Limit τ Y K J) (hK : 0 < K) (h : W*J ≤ B*K) :
    Limit τ Y W B := by
  intro w c cap S
  apply Nat.le_of_mul_le_mul_left _ hK
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left W (tail w c cap S))
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) (Nat.le_of_eq (by ac_rfl))

theorem with_tail {k : Nat} {s : State} {P : List Nat} (h : Bounds τ P W k s)
    (tail : Limit τ Y W B) (pos : 0 < W) (cap : ∀ n, w n ≤ c) :
    W*mass τ P (envelope τ w Y) ≤ den τ P*den τ Y*up (B*c^3*s.cube) W := by
  have e : W*mass τ P (envelope τ w Y) ≤ B*c^3*den τ Y*moment τ P := by
    unfold moment
    rw [← scale,← scale]
    apply mono
    intro S _
    apply Nat.le_trans (tail _ _ cap S)
    rw [Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (Nat.mul_le_mul_left W e)
  rw [Nat.mul_left_comm W]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h.cube)
  calc
    _ = den τ P*den τ Y*(B*c^3*s.cube) := by ac_rfl
    _ ≤ den τ P*den τ Y*(W*up (B*c^3*s.cube) W) := Nat.mul_le_mul_left _ (ceiling _ _ pos)
    _ = _ := by ac_rfl

end NDCSGeneral.Q3.DP
