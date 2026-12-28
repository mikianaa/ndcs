import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1032 : good (four ⟨20,20,50,31⟩ ⟨42,50,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1032 : safe ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ ⟨4190625,4453908,3185820,2912000⟩ (four ⟨20,20,50,31⟩ ⟨42,50,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1032_0 : Prices := [(⟨3,4,1,2⟩,2855322405014748001784136117500), (⟨3,4,2,1⟩,2853850744208111479638404778750), (⟨3,5,1,1⟩,2855914844972303529178130566250), (⟨4,3,2,1⟩,2857472114026309425391894054375), (⟨4,4,1,1⟩,2859073088815255858644719834375), (⟨5,3,1,1⟩,2862524599967822523467298820625)]
theorem ratesOK1032_0 : rates1032_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ ⟨4190625,4453908,3185820,2912000⟩ (four ⟨20,20,50,31⟩ ⟨42,50,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1032 := rates1032_0
def bundle1032_0 : List Claim := [
⟨⟨3,4,1,2⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨3,4,2,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨4,3,2,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,4,1,2⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩]
theorem bundleOK1032_0 : bundle1032_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ ⟨4190625,4453908,3185820,2912000⟩ (four ⟨20,20,50,31⟩ ⟨42,50,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1032) := by decide +kernel
def bundle1032 := bundle1032_0

end NDCSGeneral.Q3.Fourteen
