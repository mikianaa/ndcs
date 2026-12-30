import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1177 : good (four ⟨22,20,40,40⟩ ⟨29,21,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1177 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨534314000,507600000,464431957,464431957⟩ (four ⟨22,20,40,40⟩ ⟨29,21,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1177_0 : Prices := [(⟨3,5,1,1⟩,377960482177074285699530176498125)]
theorem ratesOK1177_0 : rates1177_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨534314000,507600000,464431957,464431957⟩ (four ⟨22,20,40,40⟩ ⟨29,21,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1177 := rates1177_0
def bundle1177_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,2,3,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,2,2,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,2,3,2⟩),none,none⟩⟩]
theorem bundleOK1177_0 : bundle1177_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨534314000,507600000,464431957,464431957⟩ (four ⟨22,20,40,40⟩ ⟨29,21,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1177) := by decide +kernel
def bundle1177 := bundle1177_0

end NDCSGeneral.Q3.Fourteen
