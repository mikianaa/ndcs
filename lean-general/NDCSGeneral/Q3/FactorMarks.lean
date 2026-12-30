import NDCSGeneral.Q3.FactoredTest
namespace NDCSGeneral.Q3.Eleven.Factor
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000


variable {n U A x y : Nat} {L : Deep.Shares} {f g : Rates}

theorem mask_low (h : marked n A) : mask n ≤ A := by
  induction n generalizing A with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [mask]
    exact Nat.le_trans (Nat.add_le_add (mark_step h).1
      (Nat.mul_le_mul_left _ (ih (mark_step h).2))) (Nat.le_of_eq (Nat.mod_add_div ..))

theorem decompose (h : marked (n+1) A) :
    A-mask (n+1) = top A + radix*(A/radix - mask n) := by
  have low := (mark_step h).1
  have cap := Nat.mul_le_mul_left radix (mask_low (mark_step h).2)
  rw [mask,top,Nat.mul_sub]
  exact (Nat.eq_sub_of_add_eq (by rw [Nat.add_add_add_comm,Nat.sub_add_cancel low,Nat.sub_add_cancel cap]; exact Nat.mod_add_div A radix)).symm

theorem subtract (h : marked (n+1) U) (q : marked (n+1) (U-(x+radix*y))) (l : x ≤ flag) :
    top (U-(x+radix*y)) = top U - x ∧
    (U-(x+radix*y))/radix = U/radix-y := by
  have a := (mark_step h).1
  have b := (mark_step q).1
  have d := Nat.mod_add_div U radix
  have r : 0 < radix := by decide
  have z : x+radix*y ≤ U := by
    by_cases t : x+radix*y ≤ U
    · exact t
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_mod] at b
    have : 0 < flag := by decide
    omega
  have e : y ≤ U/radix := (Nat.le_div_iff_mul_le r).mpr (by rw [Nat.mul_comm]; omega)
  have v : U-(x+radix*y) = U%radix-x + radix*(U/radix-y) := by
    have cap := Nat.mul_le_mul_left radix e
    rw [Nat.mul_sub]
    exact (Nat.eq_sub_of_add_eq (by rw [Nat.add_add_add_comm,Nat.sub_add_cancel (Nat.le_trans l a),Nat.sub_add_cancel cap]; exact d)).symm
  have lt : U%radix-x < radix := Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt U r)
  rw [v,top,top,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.add_mul_div_left _ _ r,
    Nat.div_eq_of_lt lt,Nat.zero_add]
  omega

theorem enclose (hu : marked L.length U) (ha : marked L.length A)
    (left : marked L.length (A-pack L f)) (right : marked L.length (U-pack L g))
    (both : marked L.length (U-pack L g-(A-mask L.length)))
    (cap : ∀ i ∈ L, f i + g i ≤ flag) : withinBox L U (fun i => f i + g i) := by
  induction L generalizing U A with
  | nil => trivial
  | cons i L ih =>
    simp only [List.length_cons,pack] at hu ha left right both
    have c := cap i (by simp)
    have l := mark_sub ha left (by omega)
    have r := mark_sub hu right (by omega)
    rw [decompose ha] at both
    have topcap : top A ≤ flag := by
      have := Nat.mod_lt A (by decide : 0 < radix)
      have : radix = flag+flag := by decide
      unfold top
      omega
    have h := mark_sub right both topcap
    rw [(subtract hu right (by omega)).1,(subtract hu right (by omega)).2] at h
    exact ⟨show f i + g i ≤ top U by omega,ih (mark_step hu).2 (mark_step ha).2 l.2 r.2 h.2
      (fun _ m => cap _ (List.mem_cons_of_mem _ m))⟩

end NDCSGeneral.Q3.Eleven.Factor
