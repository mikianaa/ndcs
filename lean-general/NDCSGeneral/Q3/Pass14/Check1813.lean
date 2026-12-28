import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1813 : good (four ⟨20,20,32,50⟩ ⟨27,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1813 : safe ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨482160000,425137856,380960151,474948474⟩ (four ⟨20,20,32,50⟩ ⟨27,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1813_0 : Prices := [(⟨4,4,1,1⟩,340908348961953412246736366967375), (⟨5,3,1,1⟩,341228322593838109673585957724625)]
theorem ratesOK1813_0 : rates1813_0.all (checkLate ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨482160000,425137856,380960151,474948474⟩ (four ⟨20,20,32,50⟩ ⟨27,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1813 := rates1813_0
def bundle1813_0 : List Claim := [
⟨⟨4,3,1,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK1813_0 : bundle1813_0.all (checkOne ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨482160000,425137856,380960151,474948474⟩ (four ⟨20,20,32,50⟩ ⟨27,23,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1813) := by decide +kernel
def bundle1813 := bundle1813_0

end NDCSGeneral.Q3.Fourteen
