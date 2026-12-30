import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1567 : good (four ⟨20,20,30,50⟩ ⟨44,23,39,42⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1567 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨6223275520,6707200000,4833303552,5885613195⟩ (four ⟨20,20,30,50⟩ ⟨44,23,39,42⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1567_0 : Prices := [(⟨3,5,1,1⟩,4641457583196473595205144038898750), (⟨4,3,1,2⟩,4637840290791941777747145543413875), (⟨5,3,1,1⟩,4647503197214197024449797860869125)]
theorem ratesOK1567_0 : rates1567_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨6223275520,6707200000,4833303552,5885613195⟩ (four ⟨20,20,30,50⟩ ⟨44,23,39,42⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1567 := rates1567_0
def bundle1567_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩]
theorem bundleOK1567_0 : bundle1567_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨6223275520,6707200000,4833303552,5885613195⟩ (four ⟨20,20,30,50⟩ ⟨44,23,39,42⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1567) := by decide +kernel
def bundle1567 := bundle1567_0

end NDCSGeneral.Q3.Fourteen
