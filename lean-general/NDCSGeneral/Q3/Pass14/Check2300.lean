import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2300 : good (four ⟨20,20,30,50⟩ ⟨20,23,40,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2300 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2572333400,3172000000,2300609388,2802624825⟩ (four ⟨20,20,30,50⟩ ⟨20,23,40,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2300_0 : Prices := [(⟨4,2,2,2⟩,2175415099054563573036080719980625)]
theorem ratesOK2300_0 : rates2300_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2572333400,3172000000,2300609388,2802624825⟩ (four ⟨20,20,30,50⟩ ⟨20,23,40,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2300 := rates2300_0
def bundle2300_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨4,2,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩]
theorem bundleOK2300_0 : bundle2300_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2572333400,3172000000,2300609388,2802624825⟩ (four ⟨20,20,30,50⟩ ⟨20,23,40,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2300) := by decide +kernel
def bundle2300 := bundle2300_0

end NDCSGeneral.Q3.Fourteen
