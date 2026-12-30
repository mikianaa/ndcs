import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1424 : good (four ⟨21,20,41,50⟩ ⟨47,50,30,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1424 : safe ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ ⟨7815435320,9744654500,8089408404,8570920809⟩ (four ⟨21,20,41,50⟩ ⟨47,50,30,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1424_0 : Prices := [(⟨3,4,1,2⟩,6435594972623644912626416027097750), (⟨3,5,1,1⟩,6451468267464001436471421931602000), (⟨4,3,1,2⟩,6442472590166863507858785606573750), (⟨4,4,1,1⟩,6457015141800772167719559301997375), (⟨5,3,1,1⟩,6463476453980895059907513529089875)]
theorem ratesOK1424_0 : rates1424_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ ⟨7815435320,9744654500,8089408404,8570920809⟩ (four ⟨21,20,41,50⟩ ⟨47,50,30,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1424 := rates1424_0
def bundle1424_0 : List Claim := [
⟨⟨1,3,3,3⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,3,3,3⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,3,3,3⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,3,3,3⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,3,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩]
theorem bundleOK1424_0 : bundle1424_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ ⟨7815435320,9744654500,8089408404,8570920809⟩ (four ⟨21,20,41,50⟩ ⟨47,50,30,23⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1424) := by decide +kernel
def bundle1424 := bundle1424_0

end NDCSGeneral.Q3.Fourteen
