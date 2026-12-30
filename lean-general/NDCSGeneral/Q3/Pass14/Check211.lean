import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted211 : good (four ⟨23,20,31,50⟩ ⟨28,36,50,49⟩ ⟨40,36,63,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room211 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨839320473871,1000000000000,800404782735,959646153846⟩ (four ⟨23,20,31,50⟩ ⟨28,36,50,49⟩ ⟨40,36,63,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates211_0 : Prices := [(⟨4,4,1,1⟩,726080579724227504820273280426529000)]
theorem ratesOK211_0 : rates211_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨839320473871,1000000000000,800404782735,959646153846⟩ (four ⟨23,20,31,50⟩ ⟨28,36,50,49⟩ ⟨40,36,63,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates211 := rates211_0
def bundle211_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),(some ⟨1,1,5,3⟩),none⟩⟩]
theorem bundleOK211_0 : bundle211_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨839320473871,1000000000000,800404782735,959646153846⟩ (four ⟨23,20,31,50⟩ ⟨28,36,50,49⟩ ⟨40,36,63,60⟩ ⟨60,60,60,60⟩) rates211) := by decide +kernel
def bundle211 := bundle211_0

end NDCSGeneral.Q3.Fourteen
