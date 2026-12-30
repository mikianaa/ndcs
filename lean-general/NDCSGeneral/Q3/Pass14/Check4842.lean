import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted4842 : good (four ⟨25,20,35,50⟩ ⟨39,46,39,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room4842 : safe ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨2073280000,2067343488,1963832640,2268213255⟩ (four ⟨25,20,35,50⟩ ⟨39,46,39,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates4842_0 : Prices := [(⟨5,3,1,1⟩,1528072690670471008024816346860625)]
theorem ratesOK4842_0 : rates4842_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨2073280000,2067343488,1963832640,2268213255⟩ (four ⟨25,20,35,50⟩ ⟨39,46,39,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates4842 := rates4842_0
def bundle4842_0 : List Claim := [
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,3,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,2,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,3,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,4,2,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,2,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,3,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,1,3⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,2,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,3,1⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,1,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,2,1⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,2,2,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,1,2⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,2,1⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK4842_0 : bundle4842_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨2073280000,2067343488,1963832640,2268213255⟩ (four ⟨25,20,35,50⟩ ⟨39,46,39,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates4842) := by decide +kernel
def bundle4842 := bundle4842_0

end NDCSGeneral.Q3.Fourteen
