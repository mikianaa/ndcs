import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1070 : good (four ⟨22,19,32,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1070 : safe ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ ⟨1683270785,1672800000,1595926476,2085410502⟩ (four ⟨22,19,32,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1070_0 : Prices := [(⟨3,4,1,2⟩,1340789787349545640930513701514625), (⟨3,4,2,1⟩,1343033658271168310976741700922375), (⟨3,5,1,1⟩,1344936208790390192123511528668250), (⟨4,3,1,2⟩,1341487393501926574332379998488750), (⟨4,3,2,1⟩,1343668705184840153771464267409375), (⟨4,4,1,1⟩,1345437188815485687349041024581375), (⟨5,3,1,1⟩,1346064578207773354538751262281375)]
theorem ratesOK1070_0 : rates1070_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ ⟨1683270785,1672800000,1595926476,2085410502⟩ (four ⟨22,19,32,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1070 := rates1070_0
def bundle1070_0 : List Claim := [
⟨⟨2,3,2,3⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨3,4,2,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨4,3,2,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,3,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK1070_0 : bundle1070_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,3,2,3⟩ ⟨1683270785,1672800000,1595926476,2085410502⟩ (four ⟨22,19,32,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1070) := by decide +kernel
def bundle1070 := bundle1070_0

end NDCSGeneral.Q3.Fourteen
