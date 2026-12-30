import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted10753 : good (four ⟨26,21,36,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room10753 : safe ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨385954012500,320456400160,335908313741,416354637335⟩ (four ⟨26,21,36,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates10753_0 : Prices := [(⟨5,3,1,1⟩,271753547808735281157957695090257750)]
theorem ratesOK10753_0 : rates10753_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨385954012500,320456400160,335908313741,416354637335⟩ (four ⟨26,21,36,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates10753 := rates10753_0
def bundle10753_0 : List Claim := [
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,3,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,2,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,3,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,2,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,3,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,1,3⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,2,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,3,1⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,2,2,2⟩),none,none⟩⟩]
theorem bundleOK10753_0 : bundle10753_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨385954012500,320456400160,335908313741,416354637335⟩ (four ⟨26,21,36,50⟩ ⟨34,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates10753) := by decide +kernel
def bundle10753 := bundle10753_0

end NDCSGeneral.Q3.Fourteen
