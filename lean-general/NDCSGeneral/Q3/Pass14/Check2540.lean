import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2540 : good (four ⟨20,20,30,50⟩ ⟨30,20,50,54⟩ ⟨62,64,32,32⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2540 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2541394845,2932480000,1907124912,2359249200⟩ (four ⟨20,20,30,50⟩ ⟨30,20,50,54⟩ ⟨62,64,32,32⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2540_0 : Prices := [(⟨3,5,1,1⟩,2016131687689749363304073274335875), (⟨4,4,1,1⟩,2018374674768551479045141890841375)]
theorem ratesOK2540_0 : rates2540_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2541394845,2932480000,1907124912,2359249200⟩ (four ⟨20,20,30,50⟩ ⟨30,20,50,54⟩ ⟨62,64,32,32⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2540 := rates2540_0
def bundle2540_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨4,4,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨3,5,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),(some ⟨3,5,1,1⟩),none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩),none⟩⟩]
theorem bundleOK2540_0 : bundle2540_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨2541394845,2932480000,1907124912,2359249200⟩ (four ⟨20,20,30,50⟩ ⟨30,20,50,54⟩ ⟨62,64,32,32⟩ ⟨60,60,60,60⟩) rates2540) := by decide +kernel
def bundle2540 := bundle2540_0

end NDCSGeneral.Q3.Fourteen
