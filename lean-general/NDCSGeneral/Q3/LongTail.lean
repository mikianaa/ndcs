import NDCSGeneral.Q3.LongStart

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells Tail
variable {X Y : Trials} {s : Family} {b z : Int}

theorem growth_scan (v : valid plan X) (m : Meter) :
    m.st.cube*growth plan X ≤ den plan X*(scan X m).st.cube := by
  induction X generalizing m with
  | nil => simp [growth,scan,den]
  | cons p X ih =>
    have := v p (by simp)
    have a : m.st.cube*(2*p-plan p+14) ≤ (2*p-plan p)*(tick p m).st.cube := by
      rw [Nat.mul_comm]
      exact ceiling _ _ (by omega)
    rw [scan,growth,den,←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ a)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (valid_cons v) _)

def top := 18*10^42

theorem growth_full (run : scan route seed = meter128) :
    weight*growth plan full ≤ den plan full*top := by
  have e := growth_scan (X := route) (valid_plan _ _) seed
  rw [run,show seed.st.cube=weight from rfl] at e
  have a : growth plan full = 780*growth plan route := by
    rw [order_full]; simp only [List.cons_append,List.nil_append,growth,
      show plan 11=6 by decide,show plan 7=2 by decide]
    omega
  rw [a,order_full,den_append,show den plan [7,11]=192 by decide +kernel,
    Nat.mul_left_comm weight]
  apply Nat.le_trans (Nat.mul_le_mul_left 780 e)
  rw [Nat.mul_left_comm,Nat.mul_comm 192,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

theorem limit_plan (n : Nat) : Limit plan (strip 262144 n) weight (rate 0) := by
  intro w c cap S
  have same : ∀ p ∈ strip 262144 n, plan p = sched p :=
    fun p h => if_pos (strip_mem.mp h).1
  obtain ⟨e,l⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) (tail_limit n w c cap S)

theorem end_bound (s : Family) (b z : Int) (Y S : Trials) :
    bill plan (billRow s b z) Y S ≤
      2*envelope plan (fun _ => 2) Y S + envelope plan (fun _ => 6) Y S := by
  have e : bill plan (fun p R => 2*(2*capacity (fun _ => 2) R p-plan p) +
      (2*capacity (fun _ => 6) R p-plan p)) Y S =
      2*envelope plan (fun _ => 2) Y S + envelope plan (fun _ => 6) Y S := by
    induction Y generalizing S with
    | nil => rfl
    | cons p Y ih => rw [bill,envelope,envelope,ih,ih]; grind
  rw [←e]
  apply bill_mono
  intro p _ R _
  have a := capacity_limit (w := more s b z) (fun _ => bit_le _) R p
  have d := capacity_limit (pool_lim s z) R p
  rw [constant_cap,constant_cap]; simp only [billRow]; omega

theorem row_tail (s : Family) (b z : Int) (v : valid plan X)
    (lim : Limit plan Y weight (rate 0)) (S : Trials) :
    weight*bill plan (billRow s b z) (X++Y) S ≤
      (weight*bill plan (billRow s b z) X S + rate 0*232*(2^S.length)^3*growth plan X)*den plan Y := by
  induction X generalizing S with
  | nil =>
    have e := lim (fun _ => 2) 2 (fun _ => Nat.le_refl _) S
    have h := lim (fun _ => 6) 6 (fun _ => Nat.le_refl _) S
    apply Nat.le_trans (Nat.mul_le_mul_left weight (end_bound s b z Y S))
    rw [Nat.mul_add,Nat.mul_left_comm weight]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 e) h)
    simp only [bill,growth,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_pow]
    exact Nat.le_of_eq (by grind)
  | cons p X ih =>
    have := v p (by simp)
    have g := cubic_step (2*p-plan p) (2^S.length) (by omega)
    have a := ih (valid_cons v) (p::S)
    have d := ih (valid_cons v) S
    rw [List.length_cons,Nat.pow_succ 2 S.length,Nat.mul_comm _ 2] at a
    rw [List.cons_append,bill,bill,den_append,growth,Nat.mul_add,Nat.mul_add weight (2*_),
      Nat.mul_left_comm weight 2,Nat.mul_left_comm weight (2*p-plan p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.mul_le_mul_left 2 a)
      (Nat.mul_le_mul_left (2*p-plan p-2) d)))
    exact Nat.le_of_eq (by grind)

theorem margin : weight*(296*10^34)+rate 0*232*top < weight*(weight*3+0) := by decide +kernel

end NDCSGeneral.Q3.Wide
