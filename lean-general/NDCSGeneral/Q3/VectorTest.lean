import NDCSGeneral.Q3.FastPrice

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def ticket (r u v w : Vec) (B : Choice) (T R : Trials) (U c : Nat) :=
  test r u v w B T R U &&
  marked 707 U &&
  decide (contribution r u v w (schedule B) T R (fun _ => 10^15)
    zeroW zeroW zeroW zeroW ≤ flag) &&
  (cost 707 U == c)

theorem last_column : ∀ s ∈ basis, quoteAt s 320 ≤ 10^15 := by
  rw [literal_eq]; decide +kernel

end NDCSGeneral.Q3.Eleven
