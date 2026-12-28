import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted3174 : good (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room3174 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13116825,12443460,11529808,13386000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates3174_0 : Prices := [(⟨3,3,1,3⟩,8388807062617351842886588981250), (⟨4,3,1,2⟩,8403088372484003535631866323125), (⟨4,4,1,1⟩,8422212159648097756358417053125), (⟨5,3,1,1⟩,8423991277474643841911779143125)]
theorem ratesOK3174_0 : rates3174_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13116825,12443460,11529808,13386000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates3174 := rates3174_0
def bundle3174_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨1,2,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨2,1,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨2,2,4,2⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨1,2,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨2,1,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨1,2,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨2,1,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨2,2,4,2⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,2,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨2,1,4,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩]
theorem bundleOK3174_0 : bundle3174_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨13116825,12443460,11529808,13386000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates3174) := by decide +kernel
def bundle3174 := bundle3174_0

end NDCSGeneral.Q3.Fourteen
