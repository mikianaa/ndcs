import NDCSGeneral.Q3.FullNet

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

abbrev bit := 159
abbrev flag := 2^bit
abbrev radix := 2^(bit+1)
def mask : Nat → Nat
  | 0 => 0
  | n+1 => flag + radix*mask n

def marked (n U : Nat) := (U &&& mask n) == mask n
def top (U : Nat) := U%radix - flag
def cost : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,U => top U + cost n (U/radix)

theorem mark_step {n U : Nat} (p : marked (n+1) U) :
    flag ≤ U%radix ∧ marked n (U/radix) := by
  have h := eq_of_beq p
  have t := congrArg (· / radix) h
  have l := congrArg (· % radix) h
  have f : flag < radix := by decide
  have r : 0 < radix := by decide
  dsimp only [radix] at t l
  rw [mask,Nat.and_div_two_pow,Nat.add_mul_div_left _ _ r,Nat.div_eq_of_lt f,Nat.zero_add] at t
  rw [mask,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt f] at l
  refine ⟨?_,beq_iff_eq.mpr t⟩
  apply Nat.le_of_not_gt
  intro bad
  have e := congrArg (fun x => Nat.testBit x bit) l
  simp only [Nat.testBit_and,Nat.testBit_lt_two_pow bad,Bool.false_and,flag,Nat.testBit_two_pow_self] at e
  contradiction

theorem mark_sub {n U x y : Nat} (p : marked (n+1) U)
    (q : marked (n+1) (U-(x+radix*y))) (s : x ≤ flag) :
    x ≤ top U ∧ marked n (U/radix-y) := by
  have a := (mark_step p).1
  have b := mark_step q
  have d := Nat.mod_add_div U radix
  have r : 0 < radix := by decide
  have f : 0 < flag := by decide
  have z : x+radix*y ≤ U := by
    by_cases h : x+radix*y ≤ U
    · exact h
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mod] at b
    omega
  have l := Nat.mod_lt U r
  have e : y ≤ U/radix := (Nat.le_div_iff_mul_le r).mpr (by rw [Nat.mul_comm]; omega)
  have v : U-(x+radix*y) = U%radix-x + radix*(U/radix-y) := by
    have h := Nat.mul_le_mul_left radix e
    rw [Nat.mul_sub]
    exact (Nat.eq_sub_of_add_eq (by rw [Nat.add_add_add_comm,Nat.sub_add_cancel (Nat.le_trans s a),Nat.sub_add_cancel h]; exact d)).symm
  rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : U%radix-x < radix),
    Nat.add_mul_div_left _ _ r,Nat.div_eq_of_lt (by omega : U%radix-x < radix),Nat.zero_add] at b
  exact ⟨by unfold top; omega,b.2⟩

abbrev Share := Curve × Nat
abbrev Rates := Share → Nat

def pack : Deep.Shares → Rates → Nat
  | [],_ => 0
  | s::L,f => f s + radix * pack L f

def withinBox : Deep.Shares → Nat → Rates → Prop
  | [],_,_ => True
  | s::L,U,f => f s ≤ top U ∧ withinBox L (U/radix) f

variable {L : Deep.Shares} {U : Nat} {f g : Rates}

theorem within_pack (p : marked L.length U) (q : marked L.length (U-pack L f))
    (s : ∀ i ∈ L, f i ≤ flag) : withinBox L U f := by
  induction L generalizing U with
  | nil => trivial
  | cons i L ih =>
    have v := mark_sub p (by rw [pack] at q; exact q) (s i (by simp))
    exact ⟨v.1,ih (mark_step p).2 v.2 (fun _ h => s _ (List.mem_cons_of_mem _ h))⟩

theorem box_le (h : withinBox L U f) (le : ∀ i ∈ L, g i ≤ f i) : withinBox L U g := by
  induction L generalizing U with
  | nil => trivial
  | cons i L ih =>
    rw [withinBox] at h
    exact ⟨Nat.le_trans (le i (by simp)) h.1,ih h.2 (fun _ m => le _ (List.mem_cons_of_mem _ m))⟩

theorem box_peak {F : Vec → Rates} (h : ∀ x ∈ options false, withinBox L U (F x)) :
    withinBox L U (fun i => peak fun x => F x i) := by
  induction L generalizing U with
  | nil => trivial
  | cons i L ih =>
    simp only [withinBox] at h
    exact ⟨peak_upper (fun x m => (h x m).1),ih (fun x m => (h x m).2)⟩

theorem box_sum (h : withinBox L U f) : tally L f ≤ cost L.length U := by
  induction L generalizing U with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [withinBox] at h
    rw [tally_cons,List.length_cons,cost]
    exact Nat.add_le_add h.1 (ih h.2)

end NDCSGeneral.Q3.Eleven
