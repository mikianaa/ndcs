import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1712 : good (four ⟨29,20,50,37⟩ ⟨38,30,55,50⟩ ⟨60,59,30,40⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1712 : safe ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨959264882532,914661492633,970504981884,1000000000000⟩ (four ⟨29,20,50,37⟩ ⟨38,30,55,50⟩ ⟨60,59,30,40⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1712_0 : Prices := [(⟨3,5,1,1⟩,739388362074868317992843117892198525)]
theorem ratesOK1712_0 : rates1712_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨959264882532,914661492633,970504981884,1000000000000⟩ (four ⟨29,20,50,37⟩ ⟨38,30,55,50⟩ ⟨60,59,30,40⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1712 := rates1712_0
def bundle1712_0 : List Claim := [
⟨⟨1,2,3,4⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩),none⟩⟩]
theorem bundleOK1712_0 : bundle1712_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨959264882532,914661492633,970504981884,1000000000000⟩ (four ⟨29,20,50,37⟩ ⟨38,30,55,50⟩ ⟨60,59,30,40⟩ ⟨60,60,60,60⟩) rates1712) := by decide +kernel
def bundle1712 := bundle1712_0

end NDCSGeneral.Q3.Fourteen
