import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted7102 : good (four ⟨48,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room7102 : safe ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨799656,878097,590728,656000⟩ (four ⟨48,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates7102_0 : Prices := [(⟨3,3,1,3⟩,494412392079587341975379664125), (⟨3,4,1,2⟩,494220907240181256714342836375), (⟨4,3,1,2⟩,494810630911275172833083104125), (⟨4,4,1,1⟩,494898425141156566411302482000), (⟨5,3,1,1⟩,495455103451070282382983697000)]
theorem ratesOK7102_0 : rates7102_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨799656,878097,590728,656000⟩ (four ⟨48,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates7102 := rates7102_0
def bundle7102_0 : List Claim := [
⟨⟨1,2,3,4⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩]
theorem bundleOK7102_0 : bundle7102_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨799656,878097,590728,656000⟩ (four ⟨48,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates7102) := by decide +kernel
def bundle7102 := bundle7102_0

end NDCSGeneral.Q3.Fourteen
