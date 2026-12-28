import NDCSGeneral.Q3.DoubleJoin
import NDCSGeneral.Q3.MarkPrice

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Twenty Tail Forward
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem largest (n : Nat) (runOK : Double.audit72 route Double.state0 = (Double.cost128,Double.state128)) :
    Small policy (suffix n) 72 183225 := by
  have v : valid policy route := valid_policy _ _
  have h := prefix_bound (g := fixed 72) (c := 72)
    (initial (τ := policy) (W := weight) (k := lastBin)) v
    (fun p _ j _ => by
      unfold fixed Twenty.scaleAt Grid.hinge
      exact Nat.le_trans (Nat.sub_le ..) (Nat.le_of_eq (by ac_rfl)))
  change run policy (fixed 72) lastBin 72 route (start weight lastBin) = _ at runOK
  rw [runOK] at h
  simp only [mass,den,Nat.one_mul,List.append_nil] at h
  have g := h.2.cube
  rw [policy_moment route v,den_reverse] at g
  exact charged n h.1 g (by decide +kernel)

def Budget (X : Trials) (a b c : Nat) :=
  Small front X 1 a ∧ Small front X 3 b ∧ Small front X 9 c

theorem price11 (n : Nat) : Budget (11::suffix n) 10 343 7150 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_3 := stepSmall (p := 11) (z := 343) b3 b6 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  exact ⟨a11_1,a11_3,a11_9⟩

theorem price7 (n : Nat) : Budget (7::suffix n) 11 709 8100 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have a7_1 := stepSmall (p := 7) (z := 11) b1 b2 (by decide)
  have a7_3 := stepSmall (p := 7) (z := 709) b3 b6 (by decide)
  have a7_9 := stepSmall (p := 7) (z := 8100) b9 b18 (by decide)
  exact ⟨a7_1,a7_3,a7_9⟩

theorem price7_11 (n : Nat) : Budget (7::11::suffix n) 25 1081 11936 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b12 := changeFront (regular n 12 8269 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have b36 : Small front (suffix n) 36 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 36) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 36 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 96) b2 b4 (by decide)
  have a7_1 := stepSmall (p := 7) (z := 25) a11_1 a11_2 (by decide)
  have a11_3 := stepSmall (p := 11) (z := 343) b3 b6 (by decide)
  have a11_6 := stepSmall (p := 11) (z := 2769) b6 b12 (by decide)
  have a7_3 := stepSmall (p := 7) (z := 1081) a11_3 a11_6 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  have a11_18 := stepSmall (p := 11) (z := 27861) b18 b36 (by decide)
  have a7_9 := stepSmall (p := 7) (z := 11936) a11_9 a11_18 (by decide)
  exact ⟨a7_1,a7_3,a7_9⟩

theorem price5 (n : Nat) : Budget (5::suffix n) 14 990 9924 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have a5_1 := stepSmall (p := 5) (z := 14) b1 b2 (by decide)
  have a5_3 := stepSmall (p := 5) (z := 990) b3 b6 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 9924) b9 b18 (by decide)
  exact ⟨a5_1,a5_3,a5_9⟩

theorem price5_11 (n : Nat) : Budget (5::11::suffix n) 32 1450 14328 ∧ Small front (5::11::suffix n) 5 4372 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b5 := changeFront (regular n 5 816 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b10 := changeFront (regular n 10 5440 (by decide) (by decide +kernel))
  have b12 := changeFront (regular n 12 8269 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have b20 := changeFront (regular n 20 21750 (by decide) (by decide +kernel))
  have b36 : Small front (suffix n) 36 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 36) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 36 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 96) b2 b4 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 32) a11_1 a11_2 (by decide)
  have a11_3 := stepSmall (p := 11) (z := 343) b3 b6 (by decide)
  have a11_6 := stepSmall (p := 11) (z := 2769) b6 b12 (by decide)
  have a5_3 := stepSmall (p := 5) (z := 1450) a11_3 a11_6 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  have a11_18 := stepSmall (p := 11) (z := 27861) b18 b36 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 14328) a11_9 a11_18 (by decide)
  have a11_5 := stepSmall (p := 11) (z := 1620) b5 b10 (by decide)
  have a11_10 := stepSmall (p := 11) (z := 8628) b10 b20 (by decide)
  have a5_5 := stepSmall (p := 5) (z := 4372) a11_5 a11_10 (by decide)
  exact ⟨⟨a5_1,a5_3,a5_9⟩,a5_5⟩

theorem price5_7 (n : Nat) : Budget (5::7::suffix n) 77 1901 15562 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b12 := changeFront (regular n 12 8269 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have b36 : Small front (suffix n) 36 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 36) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 36 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have a7_1 := stepSmall (p := 7) (z := 11) b1 b2 (by decide)
  have a7_2 := stepSmall (p := 7) (z := 272) b2 b4 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 77) a7_1 a7_2 (by decide)
  have a7_3 := stepSmall (p := 7) (z := 709) b3 b6 (by decide)
  have a7_6 := stepSmall (p := 7) (z := 3477) b6 b12 (by decide)
  have a5_3 := stepSmall (p := 5) (z := 1901) a7_3 a7_6 (by decide)
  have a7_9 := stepSmall (p := 7) (z := 8100) b9 b18 (by decide)
  have a7_18 := stepSmall (p := 7) (z := 29948) b18 b36 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 15562) a7_9 a7_18 (by decide)
  exact ⟨a5_1,a5_3,a5_9⟩

theorem price5_7_11 (n : Nat) : Budget (5::7::11::suffix n) 117 2862 21282 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b3 := changeFront (regular n 3 147 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b6 := changeFront (regular n 6 1518 (by decide) (by decide +kernel))
  have b8 := changeFront (regular n 8 3469 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b12 := changeFront (regular n 12 8269 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have b24 : Small front (suffix n) 24 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 24) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 24 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have b36 : Small front (suffix n) 36 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 36) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 36 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have b72 := changeFront (largest n Double.double_run)
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 96) b2 b4 (by decide)
  have a7_1 := stepSmall (p := 7) (z := 25) a11_1 a11_2 (by decide)
  have a11_4 := stepSmall (p := 11) (z := 859) b4 b8 (by decide)
  have a7_2 := stepSmall (p := 7) (z := 390) a11_2 a11_4 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 117) a7_1 a7_2 (by decide)
  have a11_3 := stepSmall (p := 11) (z := 343) b3 b6 (by decide)
  have a11_6 := stepSmall (p := 11) (z := 2769) b6 b12 (by decide)
  have a7_3 := stepSmall (p := 7) (z := 1081) a11_3 a11_6 (by decide)
  have a11_12 := stepSmall (p := 11) (z := 18373) b12 b24 (by decide)
  have a7_6 := stepSmall (p := 7) (z := 6203) a11_6 a11_12 (by decide)
  have a5_3 := stepSmall (p := 5) (z := 2862) a7_3 a7_6 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  have a11_18 := stepSmall (p := 11) (z := 27861) b18 b36 (by decide)
  have a7_9 := stepSmall (p := 7) (z := 11936) a11_9 a11_18 (by decide)
  have a11_36 := stepSmall (p := 11) (z := 91598) b36 b72 (by decide)
  have a7_18 := stepSmall (p := 7) (z := 41318) a11_18 a11_36 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 21282) a7_9 a7_18 (by decide)
  exact ⟨a5_1,a5_3,a5_9⟩

end NDCSGeneral.Q3.Nine
