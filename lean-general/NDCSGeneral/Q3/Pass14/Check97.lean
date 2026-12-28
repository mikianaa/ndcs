import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted97 : good (four ⟨51,50,20,20⟩ ⟨33,23,50,42⟩ ⟨40,30,61,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room97 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨507805474176,442628220177,435716663200,513091372500⟩ (four ⟨51,50,20,20⟩ ⟨33,23,50,42⟩ ⟨40,30,61,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates97_0 : Prices := [(⟨3,4,1,2⟩,372679550837455300176243941425554650)]
theorem ratesOK97_0 : rates97_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨507805474176,442628220177,435716663200,513091372500⟩ (four ⟨51,50,20,20⟩ ⟨33,23,50,42⟩ ⟨40,30,61,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates97 := rates97_0
def bundle97_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),none⟩⟩]
theorem bundleOK97_0 : bundle97_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨507805474176,442628220177,435716663200,513091372500⟩ (four ⟨51,50,20,20⟩ ⟨33,23,50,42⟩ ⟨40,30,61,60⟩ ⟨60,60,60,60⟩) rates97) := by decide +kernel
def bundle97 := bundle97_0

end NDCSGeneral.Q3.Fourteen
