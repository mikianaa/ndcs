import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted5156 : good (four ⟨33,25,30,50⟩ ⟨39,29,50,59⟩ ⟨60,60,30,37⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room5156 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨864585607908,750016320904,689205097216,1000000000000⟩ (four ⟨33,25,30,50⟩ ⟨39,29,50,59⟩ ⟨60,60,30,37⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates5156_0 : Prices := [(⟨5,3,1,1⟩,621739868767141927738557427963736700)]
theorem ratesOK5156_0 : rates5156_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨864585607908,750016320904,689205097216,1000000000000⟩ (four ⟨33,25,30,50⟩ ⟨39,29,50,59⟩ ⟨60,60,30,37⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates5156 := rates5156_0
def bundle5156_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩),none⟩⟩]
theorem bundleOK5156_0 : bundle5156_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨864585607908,750016320904,689205097216,1000000000000⟩ (four ⟨33,25,30,50⟩ ⟨39,29,50,59⟩ ⟨60,60,30,37⟩ ⟨60,60,60,60⟩) rates5156) := by decide +kernel
def bundle5156 := bundle5156_0

end NDCSGeneral.Q3.Fourteen
