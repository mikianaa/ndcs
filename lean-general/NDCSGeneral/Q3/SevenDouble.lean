import NDCSGeneral.Q3.SevenRank
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000


theorem two_prices (n : Nat) :
    Rate trial (earlyPrimes++tailList n) [] 2 569 ∧
    Rate trial (earlyPrimes++tailList n) [] 10 15572 := by
  have r6_2 : Rate trial (tailList n) [] 2 4 := by
    have e : lastPrice 2 = 4 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_4 : Rate trial (tailList n) [] 4 40 := by
    have e : lastPrice 4 = 40 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_8 : Rate trial (tailList n) [] 8 445 := by
    have e : lastPrice 8 = 445 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_16 : Rate trial (tailList n) [] 16 4069 := by
    have e : lastPrice 16 = 4069 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_32 : Rate trial (tailList n) [] 32 19447 := by
    have e : lastPrice 32 = 19447 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_64 : Rate trial (tailList n) [] 64 69138 := by
    have e : lastPrice 64 = 69138 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_128 : Rate trial (tailList n) [] 128 215883 := by
    have e : lastPrice 128 = 215883 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_10 : Rate trial (tailList n) [] 10 745 := by
    have e : lastPrice 10 = 745 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_20 : Rate trial (tailList n) [] 20 6562 := by
    have e : lastPrice 20 = 6562 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_40 : Rate trial (tailList n) [] 40 28714 := by
    have e : lastPrice 40 = 28714 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_80 : Rate trial (tailList n) [] 80 98207 := by
    have e : lastPrice 80 = 98207 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_160 : Rate trial (tailList n) [] 160 303060 := by
    have e : lastPrice 160 = 303060 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_320 : Rate trial (tailList n) [] 320 935820 := by
    have e : lastPrice 320 = 935820 := by decide +kernel
    rw [←e]
    exact lift_small (last_ok n (by decide))
  have r6_640 : Rate trial (tailList n) [] 640 10000000 := basic true (largeTariff n 640 10000000 (by decide +kernel))
  have r5_2 := charge_step (p := 23) (z := 7) r6_2 r6_4 (by decide)
  have r5_4 := charge_step (p := 23) (z := 66) r6_4 r6_8 (by decide)
  have r5_8 := charge_step (p := 23) (z := 734) r6_8 r6_16 (by decide)
  have r5_16 := charge_step (p := 23) (z := 5593) r6_16 r6_32 (by decide)
  have r5_32 := charge_step (p := 23) (z := 24116) r6_32 r6_64 (by decide)
  have r5_64 := charge_step (p := 23) (z := 81873) r6_64 r6_128 (by decide)
  have r5_10 := charge_step (p := 23) (z := 1297) r6_10 r6_20 (by decide)
  have r5_20 := charge_step (p := 23) (z := 8759) r6_20 r6_40 (by decide)
  have r5_40 := charge_step (p := 23) (z := 35120) r6_40 r6_80 (by decide)
  have r5_80 := charge_step (p := 23) (z := 115573) r6_80 r6_160 (by decide)
  have r5_160 := charge_step (p := 23) (z := 352170) r6_160 r6_320 (by decide)
  have r5_320 := charge_step (p := 23) (z := 1521894) r6_320 r6_640 (by decide)
  have r4_2 := charge_step (p := 19) (z := 12) r5_2 r5_4 (by decide)
  have r4_4 := charge_step (p := 19) (z := 114) r5_4 r5_8 (by decide)
  have r4_8 := charge_step (p := 19) (z := 1296) r5_8 r5_16 (by decide)
  have r4_16 := charge_step (p := 19) (z := 7702) r5_16 r5_32 (by decide)
  have r4_32 := charge_step (p := 19) (z := 30171) r5_32 r5_64 (by decide)
  have r4_10 := charge_step (p := 19) (z := 2188) r5_10 r5_20 (by decide)
  have r4_20 := charge_step (p := 19) (z := 11714) r5_20 r5_40 (by decide)
  have r4_40 := charge_step (p := 19) (z := 43367) r5_40 r5_80 (by decide)
  have r4_80 := charge_step (p := 19) (z := 137830) r5_80 r5_160 (by decide)
  have r4_160 := charge_step (p := 19) (z := 446794) r5_160 r5_320 (by decide)
  have r3_2 := charge_step (p := 17) (z := 20) r4_2 r4_4 (by decide)
  have r3_4 := charge_step (p := 17) (z := 205) r4_4 r4_8 (by decide)
  have r3_8 := charge_step (p := 17) (z := 2097) r4_8 r4_16 (by decide)
  have r3_16 := charge_step (p := 17) (z := 10354) r4_16 r4_32 (by decide)
  have r3_10 := charge_step (p := 17) (z := 3383) r4_10 r4_20 (by decide)
  have r3_20 := charge_step (p := 17) (z := 15380) r4_20 r4_40 (by decide)
  have r3_40 := charge_step (p := 17) (z := 53403) r4_40 r4_80 (by decide)
  have r3_80 := charge_step (p := 17) (z := 167443) r4_80 r4_160 (by decide)
  have r2_2 := charge_step (p := 13) (z := 39) r3_2 r3_4 (by decide)
  have r2_4 := charge_step (p := 13) (z := 495) r3_4 r3_8 (by decide)
  have r2_8 := charge_step (p := 13) (z := 3423) r3_8 r3_16 (by decide)
  have r2_10 := charge_step (p := 13) (z := 5283) r3_10 r3_20 (by decide)
  have r2_20 := charge_step (p := 13) (z := 20883) r3_20 r3_40 (by decide)
  have r2_40 := charge_step (p := 13) (z := 68507) r3_40 r3_80 (by decide)
  have r1_2 := charge_step (p := 11) (z := 96) r2_2 r2_4 (by decide)
  have r1_4 := charge_step (p := 11) (z := 986) r2_4 r2_8 (by decide)
  have r1_10 := charge_step (p := 11) (z := 8108) r2_10 r2_20 (by decide)
  have r1_20 := charge_step (p := 11) (z := 28961) r2_20 r2_40 (by decide)
  have r0_2 := charge_step (p := 5) (z := 569) r1_2 r1_4 (by decide)
  have r0_10 := charge_step (p := 5) (z := 15572) r1_10 r1_20 (by decide)

  exact ⟨r0_2,r0_10⟩

theorem limits : estimate [5] false = 3968 ∧ estimate [5,11] false = 4136 ∧
    estimate [5,11,13] true = 3979 := by decide +kernel

def upperP (q : Nat) := if q = 11 then 69 else if q = 13 then 58 else
  if q = 17 then 50 else if q = 19 then 44 else 42

theorem numeric {q p : Nat} (m : q ∈ [11,13,17,19,23])
    (bound : 4000*(2*p-10) ≤ 2*17279 + (2*p-12)*estimate [5,q] true) :
    p ≤ upperP q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · rw [show estimate [5,11] true = 3792 by decide +kernel] at bound
    simp [upperP]; omega
  · rw [show estimate [5,13] true = 3747 by decide +kernel] at bound
    simp [upperP]; omega
  · rw [show estimate [5,17] true = 3702 by decide +kernel] at bound
    simp [upperP]; omega
  · rw [show estimate [5,19] true = 3652 by decide +kernel] at bound
    simp [upperP]; omega
  · rw [show estimate [5,23] true = 3641 by decide +kernel] at bound
    simp [upperP]; omega

end NDCSGeneral.Q3.Eleven
