import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted3954 : good (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room3954 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates3954_0 : Prices := [(⟨3,3,1,3⟩,2904831655744118996758537575000), (⟨3,4,1,2⟩,2908103975834365233125578960000), (⟨3,5,1,1⟩,2912919454238981112431756822500)]
theorem ratesOK3954_0 : rates3954_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates3954 := rates3954_0
def bundle3954_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨2,2,2,4⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,4,1,2⟩,⟨2,2,2,4⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,5,1,1⟩,⟨2,2,2,4⟩,⟨none,none,none⟩⟩]
theorem bundleOK3954_0 : bundle3954_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates3954) := by decide +kernel
def bundle3954 := bundle3954_0

end NDCSGeneral.Q3.Fourteen
