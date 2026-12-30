import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2084 : good (four ⟨20,20,50,30⟩ ⟨22,27,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2084 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1521405600,1776000000,1595580415,1330242056⟩ (four ⟨20,20,50,30⟩ ⟨22,27,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2084_0 : Prices := [(⟨2,3,2,3⟩,1204410744192093820325366145898125), (⟨3,2,2,3⟩,1205877105948617909549689451977500)]
theorem ratesOK2084_0 : rates2084_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1521405600,1776000000,1595580415,1330242056⟩ (four ⟨20,20,50,30⟩ ⟨22,27,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2084 := rates2084_0
def bundle2084_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨2,3,2,3⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,2,2,3⟩,⟨1,1,5,3⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩]
theorem bundleOK2084_0 : bundle2084_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1521405600,1776000000,1595580415,1330242056⟩ (four ⟨20,20,50,30⟩ ⟨22,27,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2084) := by decide +kernel
def bundle2084 := bundle2084_0

end NDCSGeneral.Q3.Fourteen
