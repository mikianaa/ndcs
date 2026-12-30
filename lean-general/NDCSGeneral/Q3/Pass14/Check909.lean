import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted909 : good (four ⟨50,50,20,20⟩ ⟨40,29,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room909 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13240887,12207910,9055584,11280000⟩ (four ⟨50,50,20,20⟩ ⟨40,29,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates909_0 : Prices := [(⟨1,2,4,3⟩,8240321851689401926893465616875)]
theorem ratesOK909_0 : rates909_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13240887,12207910,9055584,11280000⟩ (four ⟨50,50,20,20⟩ ⟨40,29,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates909 := rates909_0
def bundle909_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨1,2,4,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩]
theorem bundleOK909_0 : bundle909_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13240887,12207910,9055584,11280000⟩ (four ⟨50,50,20,20⟩ ⟨40,29,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates909) := by decide +kernel
def bundle909 := bundle909_0

end NDCSGeneral.Q3.Fourteen
