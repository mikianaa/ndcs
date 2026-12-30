import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1402 : good (four ⟨26,20,33,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1402 : safe ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨106700000,92083264,86028800,102159915⟩ (four ⟨26,20,33,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1402_0 : Prices := [(⟨5,3,1,1⟩,74364091453657072805001949196875)]
theorem ratesOK1402_0 : rates1402_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨106700000,92083264,86028800,102159915⟩ (four ⟨26,20,33,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1402 := rates1402_0
def bundle1402_0 : List Claim := [
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,4,2,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,1,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,2,1⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK1402_0 : bundle1402_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨106700000,92083264,86028800,102159915⟩ (four ⟨26,20,33,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1402) := by decide +kernel
def bundle1402 := bundle1402_0

end NDCSGeneral.Q3.Fourteen
