import NDCSGeneral.Q3.CentrePrice

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Twenty Tail Forward
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def FourDigits (X : Trials) (q : Nat) :=
  ∃ a b u v, Small front X 1 a ∧ Small front X 2 b ∧ Small front X 4 u ∧ Small front X 9 v ∧
    4000+3*b+v+(q-2)*(3*a+u) < 4000*(q-1)

theorem four5 (n : Nat) : FourDigits (11::suffix n) 5 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b8 := changeFront (regular n 8 3469 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 96) b2 b4 (by decide)
  have a11_4 := stepSmall (p := 11) (z := 859) b4 b8 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  exact ⟨_,_,_,_,a11_1,a11_2,a11_4,a11_9,by decide⟩

theorem four11 (n : Nat) : FourDigits (5::suffix n) 11 := by
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b8 := changeFront (regular n 8 3469 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have a5_1 := stepSmall (p := 5) (z := 14) b1 b2 (by decide)
  have a5_2 := stepSmall (p := 5) (z := 387) b2 b4 (by decide)
  have a5_4 := stepSmall (p := 5) (z := 1936) b4 b8 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 9924) b9 b18 (by decide)
  exact ⟨_,_,_,_,a5_1,a5_2,a5_4,a5_9,by decide⟩

theorem fourLate (n q : Nat) (l : 17 ≤ q) (m : q ∈ skip n) :
    FourDigits ((skip n).erase q) q := by
  have v := legal n
  rw [first] at v
  have h : valid front (skip n) := by
    intro i t
    apply v
    simp only [skip,List.mem_cons] at t ⊢
    grind
  have b1 := changeFront (regular n 1 4 (by decide) (by decide +kernel))
  have b2 := changeFront (regular n 2 41 (by decide) (by decide +kernel))
  have b4 := changeFront (regular n 4 424 (by decide) (by decide +kernel))
  have b8 := changeFront (regular n 8 3469 (by decide) (by decide +kernel))
  have b9 := changeFront (regular n 9 4452 (by decide) (by decide +kernel))
  have b16 := changeFront (regular n 16 14951 (by decide) (by decide +kernel))
  have b18 := changeFront (regular n 18 18338 (by decide) (by decide +kernel))
  have b36 : Small front (suffix n) 36 70993 := by
    have k := changeFront (expensive n forty_run)
    have t := (envelope_order (X := suffix n) (v := fun _ => 36) (w := fun _ => 40)
      (σ := front) (τ := front) (fun _ => show 36 ≤ 40 by decide) (fun _ _ => rfl) []).2
    exact Nat.le_trans (Nat.mul_le_mul_left _ t) k
  have a11_1 := stepSmall (p := 11) (z := 10) b1 b2 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 96) b2 b4 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 32) a11_1 a11_2 (by decide)
  have a11_4 := stepSmall (p := 11) (z := 859) b4 b8 (by decide)
  have a5_2 := stepSmall (p := 5) (z := 537) a11_2 a11_4 (by decide)
  have a11_8 := stepSmall (p := 11) (z := 5681) b8 b16 (by decide)
  have a5_4 := stepSmall (p := 5) (z := 2815) a11_4 a11_8 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 7150) b9 b18 (by decide)
  have a11_18 := stepSmall (p := 11) (z := 27861) b18 b36 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 14328) a11_9 a11_18 (by decide)
  exact ⟨_,_,_,_,dummy a5_1 m h,dummy a5_2 m h,dummy a5_4 m h,dummy a5_9 m h,by omega⟩

theorem four13 (n : Nat) : FourDigits (5::11::17::19::23::(Deep.route ++ strip 262144 n)) 13 := by
  have a23_1 := stepSmall (p := 23) (z := 2) (l1 n) (l2 n) (by decide)
  have a23_2 := stepSmall (p := 23) (z := 7) (l2 n) (l4 n) (by decide)
  have a19_1 := stepSmall (p := 19) (z := 3) a23_1 a23_2 (by decide)
  have a23_4 := stepSmall (p := 23) (z := 64) (l4 n) (l8 n) (by decide)
  have a19_2 := stepSmall (p := 19) (z := 12) a23_2 a23_4 (by decide)
  have a17_1 := stepSmall (p := 17) (z := 4) a19_1 a19_2 (by decide)
  have a23_8 := stepSmall (p := 23) (z := 776) (l8 n) (l16 n) (by decide)
  have a19_4 := stepSmall (p := 19) (z := 119) a23_4 a23_8 (by decide)
  have a17_2 := stepSmall (p := 17) (z := 21) a19_2 a19_4 (by decide)
  have a11_1 := stepSmall (p := 11) (z := 7) a17_1 a17_2 (by decide)
  have a23_16 := stepSmall (p := 23) (z := 5562) (l16 n) (l32 n) (by decide)
  have a19_8 := stepSmall (p := 19) (z := 1298) a23_8 a23_16 (by decide)
  have a17_4 := stepSmall (p := 17) (z := 218) a19_4 a19_8 (by decide)
  have a11_2 := stepSmall (p := 11) (z := 50) a17_2 a17_4 (by decide)
  have a5_1 := stepSmall (p := 5) (z := 18) a11_1 a11_2 (by decide)
  have a23_32 := stepSmall (p := 23) (z := 23900) (l32 n) (l64 n) (by decide)
  have a19_16 := stepSmall (p := 19) (z := 7742) a23_16 a23_32 (by decide)
  have a17_8 := stepSmall (p := 17) (z := 2085) a19_8 a19_16 (by decide)
  have a11_4 := stepSmall (p := 11) (z := 485) a17_4 a17_8 (by decide)
  have a5_2 := stepSmall (p := 5) (z := 409) a11_2 a11_4 (by decide)
  have a23_64 := stepSmall (p := 23) (z := 81182) (l64 n) (l128 n) (by decide)
  have a19_32 := stepSmall (p := 19) (z := 30307) a23_32 a23_64 (by decide)
  have a17_16 := stepSmall (p := 17) (z := 10540) a19_16 a19_32 (by decide)
  have a11_8 := stepSmall (p := 11) (z := 3865) a17_8 a17_16 (by decide)
  have a5_4 := stepSmall (p := 5) (z := 2080) a11_4 a11_8 (by decide)
  have a23_9 := stepSmall (p := 23) (z := 1048) (l9 n) (l18 n) (by decide)
  have a23_18 := stepSmall (p := 23) (z := 7121) (l18 n) (l36 n) (by decide)
  have a19_9 := stepSmall (p := 19) (z := 1746) a23_9 a23_18 (by decide)
  have a23_36 := stepSmall (p := 23) (z := 29327) (l36 n) (l72 n) (by decide)
  have a19_18 := stepSmall (p := 19) (z := 9753) a23_18 a23_36 (by decide)
  have a17_9 := stepSmall (p := 17) (z := 2747) a19_9 a19_18 (by decide)
  have a23_72 := stepSmall (p := 23) (z := 97741) (l72 n) (l144 n) (by decide)
  have a19_36 := stepSmall (p := 19) (z := 36898) a23_36 a23_72 (by decide)
  have a17_18 := stepSmall (p := 17) (z := 13099) a19_18 a19_36 (by decide)
  have a11_9 := stepSmall (p := 11) (z := 4941) a17_9 a17_18 (by decide)
  have a23_144 := stepSmall (p := 23) (z := 298065) (l144 n) (l288 n) (by decide)
  have a19_72 := stepSmall (p := 19) (z := 118228) a23_72 a23_144 (by decide)
  have a17_36 := stepSmall (p := 17) (z := 46259) a19_36 a19_72 (by decide)
  have a11_18 := stepSmall (p := 11) (z := 19837) a17_18 a17_36 (by decide)
  have a5_9 := stepSmall (p := 5) (z := 10665) a11_9 a11_18 (by decide)
  exact ⟨_,_,_,_,a5_1,a5_2,a5_4,a5_9,by decide⟩

theorem four_price (n q : Nat) (hq : Leaf q) (ne : q ≠ 7) (m : q ∈ skip n) :
    FourDigits ((skip n).erase q) q := by
  rcases tiers hq with rfl|rfl|rfl|g
  · exact four5 n
  · contradiction
  · exact four11 n
  by_cases a : q=13
  · subst q
    have eq : suffix n = 13::17::19::23::(Deep.route ++ strip 262144 n) := by
      have k : strip 11 12 = [13,17,19,23] := by rw [strip_segment (by decide)]; decide +kernel
      unfold suffix
      rw [show 262133+n = 12+(262121+n) by omega,strip_add,k,strip_add]
      rfl
    unfold skip; rw [eq]; exact four13 n
  have := hq.ordinary.2.2.1
  have := hq.ordinary.2.2.2
  exact fourLate n q (by omega) m

end NDCSGeneral.Q3.Nine
