import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted7286 : good (four ⟨20,20,30,50⟩ ⟨46,50,20,20⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room7286 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨12730500,15500000,8687316,10378335⟩ (four ⟨20,20,30,50⟩ ⟨46,50,20,20⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates7286_0 : Prices := [(⟨3,5,1,1⟩,9247381887951615259055312285625), (⟨4,4,1,1⟩,9254392428750961942044400178125), (⟨5,3,1,1⟩,9262116025031140828151943965000)]
theorem ratesOK7286_0 : rates7286_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨12730500,15500000,8687316,10378335⟩ (four ⟨20,20,30,50⟩ ⟨46,50,20,20⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates7286 := rates7286_0
def bundle7286_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK7286_0 : bundle7286_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨12730500,15500000,8687316,10378335⟩ (four ⟨20,20,30,50⟩ ⟨46,50,20,20⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates7286) := by decide +kernel
def bundle7286 := bundle7286_0

end NDCSGeneral.Q3.Fourteen
