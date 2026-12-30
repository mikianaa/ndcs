import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted979 : good (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room979 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates979_0 : Prices := [(⟨3,4,1,2⟩,773897461800729349897812586931000), (⟨4,3,1,2⟩,774598182607673017028478024745625)]
theorem ratesOK979_0 : rates979_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates979 := rates979_0
def bundle979_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩]
theorem bundleOK979_0 : bundle979_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates979) := by decide +kernel
def bundle979 := bundle979_0

end NDCSGeneral.Q3.Fourteen
