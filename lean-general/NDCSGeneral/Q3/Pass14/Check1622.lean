import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1622 : good (four ⟨20,20,30,50⟩ ⟨33,43,43,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1622 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨5586130560,6795200000,4531922736,5512960145⟩ (four ⟨20,20,30,50⟩ ⟨33,43,43,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1622_0 : Prices := [(⟨5,3,1,1⟩,4261614169906583951997771895559125)]
theorem ratesOK1622_0 : rates1622_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨5586130560,6795200000,4531922736,5512960145⟩ (four ⟨20,20,30,50⟩ ⟨33,43,43,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1622 := rates1622_0
def bundle1622_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩]
theorem bundleOK1622_0 : bundle1622_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨5586130560,6795200000,4531922736,5512960145⟩ (four ⟨20,20,30,50⟩ ⟨33,43,43,46⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1622) := by decide +kernel
def bundle1622 := bundle1622_0

end NDCSGeneral.Q3.Fourteen
