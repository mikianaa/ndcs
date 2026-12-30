import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1749 : good (four ⟨23,21,50,30⟩ ⟨26,31,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1749 : safe ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨870837620120,983682405941,1000000000000,840696946369⟩ (four ⟨23,21,50,30⟩ ⟨26,31,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1749_0 : Prices := [(⟨3,4,1,2⟩,702161694720137130734050550302533025), (⟨4,3,1,2⟩,702813045154165452919116967677555450)]
theorem ratesOK1749_0 : rates1749_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨870837620120,983682405941,1000000000000,840696946369⟩ (four ⟨23,21,50,30⟩ ⟨26,31,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1749 := rates1749_0
def bundle1749_0 : List Claim := [
⟨⟨2,4,2,2⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK1749_0 : bundle1749_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨870837620120,983682405941,1000000000000,840696946369⟩ (four ⟨23,21,50,30⟩ ⟨26,31,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1749) := by decide +kernel
def bundle1749 := bundle1749_0

end NDCSGeneral.Q3.Fourteen
