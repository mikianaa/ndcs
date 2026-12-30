import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted3073 : good (four ⟨41,50,20,20⟩ ⟨65,51,35,44⟩ ⟨40,37,51,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room3073 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨51004998187,44668588250,32323837910,44690237500⟩ (four ⟨41,50,20,20⟩ ⟨65,51,35,44⟩ ⟨40,37,51,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates3073_0 : Prices := [(⟨1,1,3,5⟩,31687966685052730246928284795910500)]
theorem ratesOK3073_0 : rates3073_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨51004998187,44668588250,32323837910,44690237500⟩ (four ⟨41,50,20,20⟩ ⟨65,51,35,44⟩ ⟨40,37,51,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates3073 := rates3073_0
def bundle3073_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨1,1,3,5⟩,⟨3,5,1,1⟩,⟨(some ⟨3,5,1,1⟩),(some ⟨1,1,3,5⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨1,1,3,5⟩,⟨3,5,1,1⟩,⟨(some ⟨3,5,1,1⟩),(some ⟨1,1,4,4⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨1,1,3,5⟩,⟨3,5,1,1⟩,⟨(some ⟨3,5,1,1⟩),(some ⟨1,1,5,3⟩),none⟩⟩]
theorem bundleOK3073_0 : bundle3073_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨51004998187,44668588250,32323837910,44690237500⟩ (four ⟨41,50,20,20⟩ ⟨65,51,35,44⟩ ⟨40,37,51,60⟩ ⟨60,60,60,60⟩) rates3073) := by decide +kernel
def bundle3073 := bundle3073_0

end NDCSGeneral.Q3.Fourteen
