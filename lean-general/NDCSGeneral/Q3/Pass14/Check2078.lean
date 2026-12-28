import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2078 : good (four ⟨20,20,50,30⟩ ⟨50,50,39,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2078 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4719144,5240000,3771240,3007367⟩ (four ⟨20,20,50,30⟩ ⟨50,50,39,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2078_0 : Prices := [(⟨4,3,1,2⟩,3108449338599699488621913352000)]
theorem ratesOK2078_0 : rates2078_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4719144,5240000,3771240,3007367⟩ (four ⟨20,20,50,30⟩ ⟨50,50,39,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2078 := rates2078_0
def bundle2078_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,3,3,1⟩),none,none⟩⟩]
theorem bundleOK2078_0 : bundle2078_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4719144,5240000,3771240,3007367⟩ (four ⟨20,20,50,30⟩ ⟨50,50,39,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2078) := by decide +kernel
def bundle2078 := bundle2078_0

end NDCSGeneral.Q3.Fourteen
