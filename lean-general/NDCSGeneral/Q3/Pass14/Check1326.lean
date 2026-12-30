import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1326 : good (four ⟨20,20,30,50⟩ ⟨37,23,42,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1326 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨54761280,60800000,44333289,55301400⟩ (four ⟨20,20,30,50⟩ ⟨37,23,42,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1326_0 : Prices := [(⟨3,4,1,2⟩,42020072156494178888312967684625), (⟨4,3,1,2⟩,42057143663128877781837137722250)]
theorem ratesOK1326_0 : rates1326_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨54761280,60800000,44333289,55301400⟩ (four ⟨20,20,30,50⟩ ⟨37,23,42,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1326 := rates1326_0
def bundle1326_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩]
theorem bundleOK1326_0 : bundle1326_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨54761280,60800000,44333289,55301400⟩ (four ⟨20,20,30,50⟩ ⟨37,23,42,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1326) := by decide +kernel
def bundle1326 := bundle1326_0

end NDCSGeneral.Q3.Fourteen
