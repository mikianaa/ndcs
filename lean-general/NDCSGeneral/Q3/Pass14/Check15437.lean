import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted15437 : good (four ⟨26,20,33,50⟩ ⟨37,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room15437 : safe ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨7682400000,5686141552,6865098240,8152361217⟩ (four ⟨26,20,33,50⟩ ⟨37,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates15437_0 : Prices := [(⟨5,3,1,1⟩,5202414126459340419769991475219000)]
theorem ratesOK15437_0 : rates15437_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨7682400000,5686141552,6865098240,8152361217⟩ (four ⟨26,20,33,50⟩ ⟨37,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates15437 := rates15437_0
def bundle15437_0 : List Claim := [
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,3,4⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,1,4,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,3,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,2,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,3,3,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,2,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,2,3,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,1,3⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,2,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,3,3,1⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,2,2,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,1,2⟩),none,none⟩⟩,
⟨⟨3,1,3,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,2,1⟩),none,none⟩⟩]
theorem bundleOK15437_0 : bundle15437_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ ⟨7682400000,5686141552,6865098240,8152361217⟩ (four ⟨26,20,33,50⟩ ⟨37,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates15437) := by decide +kernel
def bundle15437 := bundle15437_0

end NDCSGeneral.Q3.Fourteen
