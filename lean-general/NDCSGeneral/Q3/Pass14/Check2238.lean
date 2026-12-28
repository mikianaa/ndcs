import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2238 : good (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2238 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2238_0 : Prices := [(⟨1,1,3,5⟩,1903503189895569580843478692500), (⟨1,2,3,4⟩,1900330154393566379284639505000), (⟨2,1,3,4⟩,1904275853286573304676328238125), (⟨2,2,2,4⟩,1905343045121996313755989546250), (⟨2,3,2,3⟩,1903561417269953222365226388750), (⟨3,2,2,3⟩,1906555731465512942583092213750)]
theorem ratesOK2238_0 : rates2238_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2238 := rates2238_0
def bundle2238_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨1,2,3,4⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨2,2,2,4⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨2,3,2,3⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨none,none,none⟩⟩]
theorem bundleOK2238_0 : bundle2238_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2238) := by decide +kernel
def bundle2238 := bundle2238_0

end NDCSGeneral.Q3.Fourteen
