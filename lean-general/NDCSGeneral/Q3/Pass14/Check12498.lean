import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted12498 : good (four ⟨20,20,31,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room12498 : safe ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ ⟨23332239,24600000,22551025,27480915⟩ (four ⟨20,20,31,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates12498_0 : Prices := [(⟨4,4,1,1⟩,19220714614921381334400531790000), (⟨5,3,1,1⟩,19237477777649977280911164557500)]
theorem ratesOK12498_0 : rates12498_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ ⟨23332239,24600000,22551025,27480915⟩ (four ⟨20,20,31,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates12498 := rates12498_0
def bundle12498_0 : List Claim := [
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨3,3,2,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩]
theorem bundleOK12498_0 : bundle12498_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ ⟨23332239,24600000,22551025,27480915⟩ (four ⟨20,20,31,50⟩ ⟨30,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates12498) := by decide +kernel
def bundle12498 := bundle12498_0

end NDCSGeneral.Q3.Fourteen
