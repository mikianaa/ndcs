import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2064 : good (four ⟨23,20,30,50⟩ ⟨23,24,37,50⟩ ⟨40,40,60,72⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2064 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨874019047692,959862446831,769387598253,1000000000000⟩ (four ⟨23,20,30,50⟩ ⟨23,24,37,50⟩ ⟨40,40,60,72⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2064_0 : Prices := [(⟨4,4,1,1⟩,740228517926366893321376324521456350), (⟨5,3,1,1⟩,740996029671718396008027555601165600)]
theorem ratesOK2064_0 : rates2064_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨874019047692,959862446831,769387598253,1000000000000⟩ (four ⟨23,20,30,50⟩ ⟨23,24,37,50⟩ ⟨40,40,60,72⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2064 := rates2064_0
def bundle2064_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,2,3,4⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,2,4,3⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨2,1,3,4⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,2,3,4⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,2,4,3⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨2,1,3,4⟩),none⟩⟩]
theorem bundleOK2064_0 : bundle2064_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨874019047692,959862446831,769387598253,1000000000000⟩ (four ⟨23,20,30,50⟩ ⟨23,24,37,50⟩ ⟨40,40,60,72⟩ ⟨60,60,60,60⟩) rates2064) := by decide +kernel
def bundle2064 := bundle2064_0

end NDCSGeneral.Q3.Fourteen
