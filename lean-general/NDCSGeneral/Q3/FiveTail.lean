import NDCSGeneral.Q3.FiveScore

namespace NDCSGeneral.Q3.Three
open Sieve DP Tail

variable {X Y : List Nat} {τ w : Nat → Nat} {K J c : Nat}

theorem constant_cap (c : Nat) (S : List Nat) (d : Nat) :
    capacity (fun _ => c) S d = 2^S.length*c := by
  induction S generalizing d with
  | nil => simp [capacity]
  | cons p S ih =>
    rw [capacity,ih,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^S.length) 2,Nat.mul_assoc,
      Nat.two_mul]

theorem thin_dom (cap : ∀ n, w n ≤ c) (X S : List Nat) (d : Nat) :
    thin τ (scaled τ w) X S.length d ≤ envelope τ (fun _ => c) X S := by
  induction X generalizing S d with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    rw [thin,envelope,constant_cap]
    have h : scaled τ w p S.length (d*p) ≤ 2*(2^S.length*c)-τ p :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cap _))) _
    rw [Nat.two_mul (envelope ..),←Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h)
      (ih (p::S) _)) (ih (p::S) _)) (Nat.mul_le_mul_left _ (ih S _))

theorem thin_append (v : valid τ X) (tail : Limit τ Y K J) (cap : ∀ n, w n ≤ c)
    (S : List Nat) (d : Nat) :
    K*thin τ (scaled τ w) (X++Y) S.length d ≤
    (K*thin τ (scaled τ w) X S.length d + J*(c*2^S.length)^3*growth τ X)*den τ Y := by
  induction X generalizing S d with
  | nil =>
    have e := Nat.le_trans (Nat.mul_le_mul_left K (thin_dom (τ := τ) cap Y S d))
      (tail _ c (fun _ => Nat.le_refl _) S)
    simpa [thin,growth] using e
  | cons p X ih =>
    let u := 2*p-τ p
    have hd : 2 ≤ u := by have := v p (by simp); unfold u; omega
    have a := ih (valid_cons v) (p::S) (d*p)
    have b := ih (valid_cons v) (p::S) d
    have l := ih (valid_cons v) S d
    rw [List.length_cons,Nat.pow_succ 2 S.length,←Nat.mul_assoc c,Nat.mul_comm _ 2] at a b
    rw [List.cons_append,thin,thin,den_append,growth,Nat.mul_add,Nat.mul_add,
      Nat.mul_add K,Nat.mul_left_comm K (2*p-τ p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) a) b)
      (Nat.mul_le_mul_left (u-2) l))
    have e := cubic_step u (c*2^S.length) hd
    have z := congrArg (fun n => J*n*growth τ X*den τ Y) e
    unfold u at *
    grind

def cubeRow (a : Nat) := 8^3+(a-1)*4^3

theorem row_append (v : valid τ X) (tail : Limit τ Y K J) (cap : ∀ n, w n ≤ 4) (a : Nat) :
    K*thin τ (rowScore a τ w) (X++Y) 0 1 ≤
    (K*thin τ (rowScore a τ w) X 0 1 + J*cubeRow a*growth τ X)*den τ Y := by
  have bound : ∀ n, bundle w n ≤ 8 := fun n => Nat.add_le_add (cap n) (cap _)
  have e := thin_append v tail bound [] 1
  have f := thin_append v tail cap [] 1
  simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at e f
  unfold rowScore cubeRow
  rw [thin_linear,thin_linear,Nat.one_mul,Nat.one_mul,Nat.mul_add,Nat.mul_left_comm K (a-1)]
  apply Nat.le_trans (Nat.add_le_add e (Nat.mul_le_mul_left _ f))
  exact Nat.le_of_eq (by grind)

def cubes (a b u v : Nat) := u*b*cubeRow a + v*a*cubeRow b

theorem joint_append (ok : valid τ X) (tail : Limit τ Y K J) {x : Nat → Nat}
    (cap : ∀ n, x n ≤ 3) (a b u v : Nat) :
    K*thin τ (jointScore a b u v τ x) (X++Y) 0 1 ≤
    (K*thin τ (jointScore a b u v τ x) X 0 1 + J*cubes a b u v*growth τ X)*den τ Y := by
  have e := row_append (w := firstRow x) ok tail (fun n => Nat.add_le_add_left (cap n) 1) a
  have f := row_append (w := secondRow x) ok tail
    (fun n => Nat.add_le_add_left (Nat.sub_le 3 (x n)) 1) b
  unfold jointScore cubes
  rw [thin_linear,thin_linear,Nat.mul_add,Nat.mul_left_comm K (u*b),Nat.mul_left_comm K (v*a)]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.mul_le_mul_left _ f))
  exact Nat.le_of_eq (by grind)

end NDCSGeneral.Q3.Three
