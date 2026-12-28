import NDCSGeneral.Q3.FactorMarks
namespace NDCSGeneral.Q3.Eleven.Factor
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000


variable {r u v w X Y Z S : Vec} {B : Choice} {T R : Trials}

theorem value_eq (r u v w : Vec) (τ : Schedules) (T R : Trials) (g : ShapeFn)
    (X Y Z S : Vec) :
    initial3 r u v (fee w τ T R g) (X,Y,Z) + fourth (fee w τ T R g) (sum3 X Y Z) S =
      contribution r u v w τ T R g X Y Z S := by
  rw [←charge_eq]
  simp only [charge,at4_eq,Pure.bill,Pure.pool,initial3,fourth,sum3]
  ac_rfl

def part (r u v w : Vec) (τ : Schedules) (T R : Trials) (t : Trio) (i : Share) :=
  initial3 r u v (fee w τ T R (quoteAt i)) t
def rest (w : Vec) (τ : Schedules) (T R : Trials) (W S : Vec) (i : Share) :=
  fourth (fee w τ T R (quoteAt i)) W S

theorem last_eq (w : Vec) (τ : Schedules) (T R : Trials) (g : ShapeFn)
    (X Y Z S : Vec) :
    fourth (fee w τ T R g) (sum3 X Y Z) S =
      contribution ⟨1,1,1,1⟩ ⟨10,10,10,10⟩ zeroW w τ T R g X Y Z S := by
  rw [←charge_eq]
  simp [charge,at4_eq,Pure.bill,Pure.pool,fourth,sum3]

theorem rest_eq (w : Vec) (τ : Schedules) (T R : Trials) (X Y Z S : Vec) :
    fourth (fee w τ T R table) (sum3 X Y Z) S =
      pack basis (rest w τ T R (sum3 X Y Z) S) := by
  simp only [table_eq,last_eq,show
    rest w τ T R (sum3 X Y Z) S = (fun i => fourth (fee w τ T R (quoteAt i)) (sum3 X Y Z) S) from rfl]
  exact Eleven.pack_price _ _ _ _ _ _ _ _ _ _ _ basis

theorem pack_sum (L : Deep.Shares) (f g : Rates) :
    pack L (fun i => f i + g i) = pack L f + pack L g := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [pack,pack,pack,ih,Nat.mul_add]; omega

theorem part_eq (r u v w : Vec) (τ : Schedules) (T R : Trials) (X Y Z : Vec) :
    initial3 r u v (fee w τ T R table) (X,Y,Z) =
      pack basis (part r u v w τ T R (X,Y,Z)) := by
  apply Nat.add_right_cancel (m := fourth (fee w τ T R table) (sum3 X Y Z) zeroW)
  rw [value_eq,rest_eq,←pack_sum,table_eq]
  unfold packed
  rw [Eleven.pack_price]
  exact congrArg (pack basis) (funext fun i => (value_eq r u v w τ T R (quoteAt i) X Y Z zeroW).symm)

end NDCSGeneral.Q3.Eleven.Factor
