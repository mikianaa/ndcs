import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1225 : good (four ⟨27,24,50,31⟩ ⟨55,50,30,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1225 : safe ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨978851200944,922982322942,1000000000000,936051791545⟩ (four ⟨27,24,50,31⟩ ⟨55,50,30,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1225_0 : Prices := [(⟨3,3,1,3⟩,680833138941993090589493628786604125), (⟨3,4,1,2⟩,683138716178823438318629136151613000), (⟨4,3,1,2⟩,683455872547032205621972819158568000)]
theorem ratesOK1225_0 : rates1225_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨978851200944,922982322942,1000000000000,936051791545⟩ (four ⟨27,24,50,31⟩ ⟨55,50,30,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1225 := rates1225_0
def bundle1225_0 : List Claim := [
⟨⟨1,1,4,4⟩,⟨3,3,1,3⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK1225_0 : bundle1225_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨978851200944,922982322942,1000000000000,936051791545⟩ (four ⟨27,24,50,31⟩ ⟨55,50,30,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1225) := by decide +kernel
def bundle1225 := bundle1225_0

end NDCSGeneral.Q3.Fourteen
