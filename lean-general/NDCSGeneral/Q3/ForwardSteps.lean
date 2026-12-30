import NDCSGeneral.Q3.ForwardMeter
import NDCSGeneral.Q3.FourVariants

namespace NDCSGeneral.Q3.Forward
open DP Sieve Three Twenty

def front (p : Nat) := if p < 11 then 2 else policy p

theorem pack (τ w : Nat → Nat) (S R X : Trials) :
    envelope τ w X (S++R) = envelope τ (capacity w R) X S := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih => rw [envelope,envelope,Pure.pack_cap,←List.cons_append,ih,ih]

theorem twice (τ : Nat → Nat) (X : Trials) (p c : Nat) :
    envelope τ (fun _ => c) X [p] = envelope τ (fun _ => 2*c) X [] := by
  simpa only [List.nil_append,capacity,Nat.two_mul] using pack τ (fun _ => c) [] [p] X

theorem stepSmall {p a b c z : Nat} {X : Trials} (x : Small front X c a)
    (y : Small front X (2*c) b)
    (h : 1000*(2*c-front p)+2*b+(2*p-front p-2)*a ≤ (2*p-front p)*z) :
    Small front (p::X) c z := by
  unfold Small at *
  rw [envelope,capacity,twice,den]
  rw [Nat.mul_add,Nat.mul_add 1000,Nat.mul_left_comm 1000 2,
    Nat.mul_left_comm 1000 (2*p-front p-2)]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ y))
    (Nat.mul_le_mul_left _ x))
  simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (2*p-front p) z,
    Nat.mul_left_comm (2*p-front p) z] using Nat.mul_le_mul_right (den front X) h

theorem changeFront {c z n : Nat} (h : Small policy (suffix n) c z) :
    Small front (suffix n) c z := by
  have same : ∀ p ∈ suffix n, front p = policy p := fun p m =>
    if_neg (by have := (strip_mem.mp m).1; omega)
  obtain ⟨e,g⟩ := envelope_order (v := fun _ => c) (fun _ => Nat.le_refl _) same []
  rw [Small,e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) h

set_option maxHeartbeats 1000000
theorem prices (n : Nat) (ok : audit40 route state0 = (cost128,state128)) :
    (Small front (5::7::suffix n) 1 77 ∧ Small front (5::7::suffix n) 5 5106) ∧
    (Small front (5::7::11::suffix n) 1 117 ∧ Small front (5::7::11::suffix n) 5 7059) := by
  have h1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have h2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have h4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have h5 := changeFront (regular n 5 816 (by decide) (by decide +kernel))
  have h8 := changeFront (regular n 8 3469 (by decide) (by decide +kernel))
  have h10 := changeFront (regular n 10 5440 (by decide) (by decide +kernel))
  have h20 := changeFront (regular n 20 21750 (by decide) (by decide +kernel))
  have h40 := changeFront (expensive n ok)
  have a7_1 := stepSmall (p := 7) (z := 11) h1 h2 (by decide)
  have a7_2 := stepSmall (p := 7) (z := 272) h2 h4 (by decide)
  have a7_4 := stepSmall (p := 7) (z := 1432) h4 h8 (by decide)
  have a7_5 := stepSmall (p := 7) (z := 2254) h5 h10 (by decide)
  have a7_10 := stepSmall (p := 7) (z := 9659) h10 h20 (by decide)
  have a7_20 := stepSmall (p := 7) (z := 33124) h20 h40 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 77) a7_1 a7_2 (by decide)
  have a5_2 := stepSmall (p := 5) (z := 812) a7_2 a7_4 (by decide)
  have a5_5 := stepSmall (p := 5) (z := 5106) a7_5 a7_10 (by decide)
  have a5_10 := stepSmall (p := 5) (z := 17776) a7_10 a7_20 (by decide)
  have b11_1 := stepSmall (p := 11) (z := 10) h1 h2 (by decide)
  have b11_2 := stepSmall (p := 11) (z := 96) h2 h4 (by decide)
  have b11_4 := stepSmall (p := 11) (z := 859) h4 h8 (by decide)
  have b11_5 := stepSmall (p := 11) (z := 1620) h5 h10 (by decide)
  have b11_10 := stepSmall (p := 11) (z := 8628) h10 h20 (by decide)
  have b11_20 := stepSmall (p := 11) (z := 31071) h20 h40 (by decide)
  have b7_1 := stepSmall (p := 7) (z := 25) b11_1 b11_2 (by decide)
  have b7_2 := stepSmall (p := 7) (z := 390) b11_2 b11_4 (by decide)
  have b7_5 := stepSmall (p := 7) (z := 3455) b11_5 b11_10 (by decide)
  have b7_10 := stepSmall (p := 7) (z := 13869) b11_10 b11_20 (by decide)
  have b5_1 := stepSmall (p := 5) (z := 117) b7_1 b7_2 (by decide)
  have b5_5 := stepSmall (p := 5) (z := 7059) b7_5 b7_10 (by decide)
  exact ⟨⟨a5_1,a5_5⟩,b5_1,b5_5⟩

end NDCSGeneral.Q3.Forward
