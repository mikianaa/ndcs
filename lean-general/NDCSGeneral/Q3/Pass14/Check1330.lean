import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1330 : good (four ⟨20,20,30,50⟩ ⟨33,45,43,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1330 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3873500000,4243233322,2892483055,3564620125⟩ (four ⟨20,20,30,50⟩ ⟨33,45,43,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1330_0 : Prices := [(⟨3,5,1,1⟩,2723494562276378765104959027187500)]
theorem ratesOK1330_0 : rates1330_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3873500000,4243233322,2892483055,3564620125⟩ (four ⟨20,20,30,50⟩ ⟨33,45,43,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1330 := rates1330_0
def bundle1330_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩]
theorem bundleOK1330_0 : bundle1330_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3873500000,4243233322,2892483055,3564620125⟩ (four ⟨20,20,30,50⟩ ⟨33,45,43,48⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1330) := by decide +kernel
def bundle1330 := bundle1330_0

end NDCSGeneral.Q3.Fourteen
