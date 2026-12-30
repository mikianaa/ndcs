import NDCSGeneral.Q3.TreeIndex

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
set_option maxRecDepth 35000

def forest2466 := incidences.flatMap row2466
theorem count2466 : forest2466.length = 696 ∧ totals forest2466 = (16788,15278592) := by decide +kernel

def forest3366 := incidences.flatMap row3366
theorem count3366 : forest3366.length = 20 ∧ totals forest3366 = (182,439040) := by decide +kernel

end NDCSGeneral.Q3.Eleven
