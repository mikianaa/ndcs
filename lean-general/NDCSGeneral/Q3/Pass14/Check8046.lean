import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted8046 : good (four ⟨34,24,50,30⟩ ⟨40,29,50,51⟩ ⟨40,35,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room8046 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨14730446297,12278229600,17597507585,18533040000⟩ (four ⟨34,24,50,30⟩ ⟨40,29,50,51⟩ ⟨40,35,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates8046_0 : Prices := [(⟨5,3,1,1⟩,11846304121501760177087164983456375)]
theorem ratesOK8046_0 : rates8046_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨14730446297,12278229600,17597507585,18533040000⟩ (four ⟨34,24,50,30⟩ ⟨40,29,50,51⟩ ⟨40,35,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates8046 := rates8046_0
def bundle8046_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,4,4⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨1,1,5,3⟩),none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),none⟩⟩]
theorem bundleOK8046_0 : bundle8046_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨14730446297,12278229600,17597507585,18533040000⟩ (four ⟨34,24,50,30⟩ ⟨40,29,50,51⟩ ⟨40,35,60,60⟩ ⟨60,60,60,60⟩) rates8046) := by decide +kernel
def bundle8046 := bundle8046_0

end NDCSGeneral.Q3.Fourteen
