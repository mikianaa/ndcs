import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted3438 : good (four ⟨30,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room3438 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨795069,900000,633380,633380⟩ (four ⟨30,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates3438_0 : Prices := [(⟨2,4,2,2⟩,516509808136729441544606650000), (⟨3,3,1,3⟩,518512265801870848347996164375), (⟨3,3,2,2⟩,517028275498188606387830008125), (⟨3,5,1,1⟩,518399413376248455878037953125), (⟨4,2,2,2⟩,517557337123570480818945752500)]
theorem ratesOK3438_0 : rates3438_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨795069,900000,633380,633380⟩ (four ⟨30,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates3438 := rates3438_0
def bundle3438_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨2,4,2,2⟩,⟨1,1,4,4⟩,⟨none,none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,3,1,3⟩,⟨1,1,4,4⟩,⟨none,none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,3,2,2⟩,⟨1,1,4,4⟩,⟨none,none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,3,2,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,3,3,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨2,4,2,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,3,1,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,3,2,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,3,3,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,4,1,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨3,4,2,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨4,2,2,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨4,3,1,2⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,4,4⟩,⟨(some ⟨4,3,2,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,2,2,2⟩,⟨1,1,4,4⟩,⟨none,none,none⟩⟩]
theorem bundleOK3438_0 : bundle3438_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨795069,900000,633380,633380⟩ (four ⟨30,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates3438) := by decide +kernel
def bundle3438 := bundle3438_0

end NDCSGeneral.Q3.Fourteen
