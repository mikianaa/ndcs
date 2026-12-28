import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2951 : good (four ⟨23,21,50,30⟩ ⟨47,54,23,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2951 : safe ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨154889000000,158481471750,126469839840,104268281333⟩ (four ⟨23,21,50,30⟩ ⟨47,54,23,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2951_0 : Prices := [(⟨3,4,1,2⟩,102753618311165123556509370902571750), (⟨4,3,1,2⟩,102856288956372612900452007844478500)]
theorem ratesOK2951_0 : rates2951_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨154889000000,158481471750,126469839840,104268281333⟩ (four ⟨23,21,50,30⟩ ⟨47,54,23,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2951 := rates2951_0
def bundle2951_0 : List Claim := [
⟨⟨2,4,2,2⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,4,2,2⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩]
theorem bundleOK2951_0 : bundle2951_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ ⟨154889000000,158481471750,126469839840,104268281333⟩ (four ⟨23,21,50,30⟩ ⟨47,54,23,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2951) := by decide +kernel
def bundle2951 := bundle2951_0

end NDCSGeneral.Q3.Fourteen
