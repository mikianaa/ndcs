import NDCSGeneral.Q3.OffFive

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def maxFee (p j : Nat) := 8*2^j-schedule p
theorem max_cap (p j : Nat) : maxFee p j ≤ 2*4*2^j := Nat.sub_le .. 

end NDCSGeneral.Q3.Thirteen
