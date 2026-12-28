import NDCSGeneral.Q3.Pass14.Shared
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def lane (x t : Nat) := x + radix*t
def bits (n x y : Nat) := (mask n + x - y) &&& mask n
def selectBits (n x y : Nat) :=
  let m := bits n x y
  y ^^^ ((y ^^^ x) &&& (m - (m >>> 159)))

variable {a b c d x y z : Nat}

theorem smaller : flag < radix := by decide

theorem lane_low (h : a < radix) (b : Nat) : lane a b % radix = a := by
  rw [lane,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem lane_high (h : a < radix) (b : Nat) : lane a b / radix = b := by
  rw [lane,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt h,Nat.zero_add]

theorem lane_and (ha : a < radix) (hc : c < radix) :
    lane a b &&& lane c d = lane (a &&& c) (b &&& d) := by
  conv => lhs; rw [←Nat.mod_add_div (lane a b &&& lane c d) radix,Nat.and_mod_two_pow,Nat.and_div_two_pow,
    lane_low ha,lane_low hc,lane_high ha,lane_high hc]
  rfl

theorem lane_xor (ha : a < radix) (hc : c < radix) :
    lane a b ^^^ lane c d = lane (a ^^^ c) (b ^^^ d) := by
  conv => lhs; rw [←Nat.mod_add_div (lane a b ^^^ lane c d) radix,Nat.xor_mod_two_pow,Nat.xor_div_two_pow,
    lane_low ha,lane_low hc,lane_high ha,lane_high hc]
  rfl

theorem top_bit (h : x < radix) : x &&& flag = if flag ≤ x then flag else 0 := by
  have dbl : radix = flag+flag := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,flag,Nat.testBit_two_pow]
  by_cases e : Eleven.bit = i
  · subst i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · have ht : x / flag = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [ht,Nat.testBit_two_pow]; rfl
    · rw [Nat.div_eq_of_lt (by omega : x < 2^Eleven.bit)]
      simp
  simp [e]; split <;> simp [e]

theorem lane_bits {n : Nat} (ha : a < flag) (hc : c < flag) (hd : d ≤ mask n) :
    bits (n+1) (lane a b) (lane c d) =
    lane (if c ≤ a then flag else 0) (bits n b d) := by
  have dbl : radix = flag+flag := by decide
  have e : mask (n+1) + lane a b - lane c d =
      lane (flag+a-c) (mask n + b - d) := by
    have t := Nat.mul_le_mul_left radix (Nat.le_trans hd (Nat.le_add_right (mask n) b))
    rw [Nat.mul_add] at t
    rw [mask,lane,lane,lane,Nat.mul_sub,Nat.mul_add]
    omega
  have l : flag+a-c < radix := by omega
  unfold bits
  rw [e,show mask (n+1) = lane flag (mask n) from rfl,lane_and l smaller,top_bit l]
  simp only [
    show flag ≤ flag+a-c ↔ c ≤ a by omega]

theorem divisible (n x y : Nat) : flag ∣ bits n x y := by
  apply Nat.dvd_of_mod_eq_zero
  have h : mask n % flag = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [mask,show radix = flag*2 by decide, Nat.mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_right ..))
  rw [bits,Nat.and_mod_two_pow,h,Nat.and_zero]

theorem select_mask (h : flag ∣ y) :
    lane x y - (lane x y >>> 159) = lane (x-x/flag) (y-y/flag) := by
  obtain ⟨t,rfl⟩ := h
  have hy : flag*t/flag = t := Nat.mul_div_cancel_left _ (by decide)
  have hx : x/flag ≤ x := Nat.div_le_self ..
  rw [Nat.shiftRight_eq_div_pow,lane,lane,hy,Nat.mul_left_comm radix flag,
    Nat.add_mul_div_left _ _ (by decide : 0 < flag),Nat.mul_sub,
    Nat.mul_left_comm radix flag]
  have z := Nat.mul_le_mul_left radix (Nat.le_trans (Nat.le_of_eq hy.symm) (Nat.div_le_self ..))
  rw [Nat.mul_left_comm radix flag] at z
  omega

theorem select_step {n : Nat} (ha : a < flag) (hc : c < flag) (hd : d ≤ mask n) :
    selectBits (n+1) (lane a b) (lane c d) = lane (max a c) (selectBits n b d) := by
  have l := Nat.lt_trans ha smaller
  have k := Nat.lt_trans hc smaller
  have f := Nat.xor_lt_two_pow hc ha
  unfold selectBits
  dsimp only
  rw [lane_bits ha hc hd,select_mask (divisible ..),lane_xor k l]
  split <;> rename_i e
  · rw [Nat.div_self (by decide : 0 < flag),lane_and (Nat.lt_trans f smaller)
      (by decide : flag-1 < radix),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt f,
      lane_xor k (Nat.lt_trans f smaller),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.max_eq_left e
      ]
    rw [Nat.shiftRight_eq_div_pow]
  · rw [Nat.zero_sub,lane_and (Nat.lt_trans f smaller) (by decide : 0 < radix),
      Nat.and_zero,lane_xor k (by decide : 0 < radix),Nat.xor_zero,Nat.max_eq_right (by omega)]
    rw [Nat.shiftRight_eq_div_pow]

end NDCSGeneral.Q3.Fourteen
