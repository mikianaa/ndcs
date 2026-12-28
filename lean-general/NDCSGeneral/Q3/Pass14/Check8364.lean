import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted8364 : good (four ⟨25,20,35,50⟩ ⟨37,24,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room8364 : safe ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨47101795840,49156800000,52676332800,60516905757⟩ (four ⟨25,20,35,50⟩ ⟨37,24,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates8364_0 : Prices := [(⟨5,3,1,1⟩,39653026348170010912216190146950000)]
theorem ratesOK8364_0 : rates8364_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨47101795840,49156800000,52676332800,60516905757⟩ (four ⟨25,20,35,50⟩ ⟨37,24,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates8364 := rates8364_0
def bundle8364_0 : List Claim := [
⟨⟨2,2,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK8364_0 : bundle8364_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,2,3,3⟩ ⟨47101795840,49156800000,52676332800,60516905757⟩ (four ⟨25,20,35,50⟩ ⟨37,24,49,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates8364) := by decide +kernel
def bundle8364 := bundle8364_0

end NDCSGeneral.Q3.Fourteen
