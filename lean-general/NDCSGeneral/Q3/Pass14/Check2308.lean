import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2308 : good (four ⟨19,21,32,50⟩ ⟨50,50,26,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2308 : safe ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨854560000,794268048,613903260,772880087⟩ (four ⟨19,21,32,50⟩ ⟨50,50,26,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2308_0 : Prices := [(⟨5,3,1,1⟩,579084914477239245538839159647500)]
theorem ratesOK2308_0 : rates2308_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨854560000,794268048,613903260,772880087⟩ (four ⟨19,21,32,50⟩ ⟨50,50,26,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2308 := rates2308_0
def bundle2308_0 : List Claim := [
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨2,4,2,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,1,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,4,2,1⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,1,2⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,3,2,1⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,2,2,3⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK2308_0 : bundle2308_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ ⟨854560000,794268048,613903260,772880087⟩ (four ⟨19,21,32,50⟩ ⟨50,50,26,26⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2308) := by decide +kernel
def bundle2308 := bundle2308_0

end NDCSGeneral.Q3.Fourteen
