import NDCSGeneral.Q3.Endpoint
import NDCSGeneral.Q3.Checkpoints

namespace NDCSGeneral.Q3.DP
open Sieve Three

theorem run_join (τ : Nat → Nat) (g : Nat → Nat → Nat) (k c : Nat)
    (X Y : List Nat) (s : State) :
    run τ g k c (X++Y) s =
    let t := run τ g k c X s
    let u := run τ g k c Y t.2
    (t.1+u.1,u.2) := by
  induction X generalizing s <;> simp [run, *,Nat.add_assoc]

def Checked (i : Nat) (s : State) (x : Nat) :=
  compute (primes 5 (i*4096)) (start weight lastBin) = (x,s)

theorem checked_zero : Checked 0 s0 z0 := by
  have h : primes 5 0 = [] := by simp [primes,List.range_succ]
  unfold Checked
  rw [Nat.zero_mul,h]
  rfl

theorem checked_next {i x y : Nat} {s t : State} (hi : i < 64)
    (h : Checked i s x) (v : verified i s t x y) : Checked (i+1) t y := by
  obtain ⟨v,le⟩ := v
  unfold Checked at h ⊢
  unfold compute at h v ⊢
  rw [Nat.succ_mul,primes_strip,strip_segment (by omega),run_join,h]
  dsimp only
  rw [v]
  exact congrArg (fun a => (a,t)) (Nat.add_sub_of_le le)

theorem den_reverse (τ : Nat → Nat) (X : List Nat) : den τ X.reverse = den τ X := by
  induction X with
  | nil => rfl
  | cons p X ih =>
    rw [List.reverse_cons,den_append,ih,den,den,den,Nat.mul_one,Nat.mul_comm]

theorem leaf_primes (N : Nat) : ∀ p ∈ primes 5 N, Leaf p :=
  fun _ h => ⟨(primes_mem.mp h).2.1,(primes_mem.mp h).2.2.2⟩

def remainder := up (rate 0 * 3^3 * s64.cube) weight

theorem margin : 480*(z64+remainder) + 47*weight < 480*weight := by decide +kernel

/-- Use the count law and charge the sparse exceptions in the prefix only.
Beyond it the continuation permits all three copies without restriction. -/
theorem joined {X Y : List Nat} {U : Slots}
    (ho : ∀ k n, U k n → Ordinary n) (nr : ∀ p, Leaf p → ¬repeated U p)
    (sm : few U) (nd : X.Nodup) (pr : ∀ p ∈ X, Leaf p)
    (vY : valid sched Y) (tail : Limit sched Y weight (rate 0))
    (calcX : compute X (start weight lastBin) = (z64,s64)) :
    envelope sched (copies [1,3,6] U) (X++Y) [] < den sched (X++Y) := by
  have vx := sched_valid X pr
  have pre := prefix_bound (g := base sched) (c := 3)
    (initial (τ := sched) (W := weight) (k := lastBin)) vx (fun p _ j _ => base_cap p j)
  unfold compute at calcX
  rw [calcX] at pre
  simp only [mass,den,Nat.one_mul,List.append_nil] at pre
  have sp := sparse_bill ho nr sm nd pr vx (fun p h => sched_floor p (pr _ h))
  have fin := with_tail pre.2 tail (by decide +kernel) (copies_max U)
  rw [den_reverse] at fin
  have h : weight*bill sched (byCount (base sched)) X [] ≤ den sched X*z64 := pre.1
  let D := den sched X
  let E := den sched Y
  let A := envelope sched (copies [1,3,6] U) X []
  let F := mass sched X.reverse (envelope sched (copies [1,3,6] U) Y)
  have f : weight*F ≤ D*E*remainder := fin
  have p : 480*weight*A ≤ (480*z64 + 47*weight)*D := by
    have a := Nat.mul_le_mul_left weight sp
    have b := Nat.mul_le_mul_left 480 h
    rw [Nat.mul_add,Nat.mul_left_comm weight 480,Nat.mul_left_comm weight 480,
      Nat.mul_left_comm weight 47] at a
    rw [Nat.mul_assoc 480 weight,Nat.mul_comm weight A]
    change 480*(A*weight) ≤ _
    rw [Nat.mul_comm A weight]
    apply Nat.le_trans a
    apply Nat.le_trans (Nat.add_le_add b (Nat.le_refl _))
    unfold D
    exact Nat.le_of_eq (by grind)
  have eq := DP.split (τ := sched) (w := copies [1,3,6] U) X Y []
  rw [mass,mass,List.append_nil] at eq
  rw [eq,den_append]
  change E*A+F < D*E
  have z := Nat.mul_lt_mul_of_pos_right margin (Nat.mul_pos (den_pos vx) (den_pos vY))
  apply Nat.lt_of_mul_lt_mul_left (a := 480*weight)
  calc
    _ = E*(480*weight*A) + 480*(weight*F) := by grind
    _ ≤ E*((480*z64+47*weight)*D) + 480*(D*E*remainder) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ p) (Nat.mul_le_mul_left _ f)
    _ = (480*(z64+remainder)+47*weight)*(D*E) := by grind
    _ < _ := z

end NDCSGeneral.Q3.DP
