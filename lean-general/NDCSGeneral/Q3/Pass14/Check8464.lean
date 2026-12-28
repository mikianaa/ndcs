import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted8464 : good (four ⟨27,24,32,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room8464 : safe ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ ⟨2077600000,2328887680,1727445960,2233817341⟩ (four ⟨27,24,32,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates8464_0 : Prices := [(⟨3,4,1,2⟩,1577801715886660380605477040021250), (⟨3,5,1,1⟩,1578005924960588714675125180581250), (⟨4,3,1,2⟩,1579922380996792802371323518436875), (⟨4,3,2,1⟩,1578410254777586978216476234534375), (⟨4,4,1,1⟩,1579980628220900293899978469807500), (⟨5,3,1,1⟩,1582066931897385907517043260048750)]
theorem ratesOK8464_0 : rates8464_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ ⟨2077600000,2328887680,1727445960,2233817341⟩ (four ⟨27,24,32,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates8464 := rates8464_0
def bundle8464_0 : List Claim := [
⟨⟨2,2,2,4⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,3,2,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,3,2,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,2,2,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK8464_0 : bundle8464_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,2,2,4⟩ ⟨2077600000,2328887680,1727445960,2233817341⟩ (four ⟨27,24,32,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates8464) := by decide +kernel
def bundle8464 := bundle8464_0

end NDCSGeneral.Q3.Fourteen
