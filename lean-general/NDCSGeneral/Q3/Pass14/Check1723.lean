import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1723 : good (four ⟨20,20,30,50⟩ ⟨30,33,40,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1723 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨10953150000,11191880700,8017419333,10045285250⟩ (four ⟨20,20,30,50⟩ ⟨30,33,40,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1723_0 : Prices := [(⟨3,4,1,2⟩,7712876677650464452328690924270625), (⟨4,3,1,2⟩,7719809516678361923043510971921250)]
theorem ratesOK1723_0 : rates1723_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨10953150000,11191880700,8017419333,10045285250⟩ (four ⟨20,20,30,50⟩ ⟨30,33,40,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1723 := rates1723_0
def bundle1723_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,4,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩]
theorem bundleOK1723_0 : bundle1723_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨10953150000,11191880700,8017419333,10045285250⟩ (four ⟨20,20,30,50⟩ ⟨30,33,40,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1723) := by decide +kernel
def bundle1723 := bundle1723_0

end NDCSGeneral.Q3.Fourteen
