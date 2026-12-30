import NDCSGeneral.Q3.Pass11

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

def fullFee (p j : Nat) :=
  3*(6*2^j-schedule p)+(14*2^j-schedule p)

theorem full_cap (p j : Nat) : fullFee p j ≤ 2*16*2^j := by
  simp only [fullFee]; omega

end NDCSGeneral.Q3.Twelve
