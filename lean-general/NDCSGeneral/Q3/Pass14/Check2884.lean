import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted2884 : good (four ⟨28,21,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room2884 : safe ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨218000000,187170000,221387175,205060392⟩ (four ⟨28,21,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates2884_0 : Prices := [(⟨3,4,1,2⟩,143772507640223369068274563199375), (⟨3,5,1,1⟩,144051751999600690843158402878750), (⟨4,3,1,2⟩,143796242463377224704513962398125), (⟨4,3,2,1⟩,143708997449876100981316102656875), (⟨4,4,1,1⟩,144056064956414564223320305165625), (⟨5,3,1,1⟩,144074636204752294052070606931250)]
theorem ratesOK2884_0 : rates2884_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨218000000,187170000,221387175,205060392⟩ (four ⟨28,21,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates2884 := rates2884_0
def bundle2884_0 : List Claim := [
⟨⟨2,1,3,4⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,3,2,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩]
theorem bundleOK2884_0 : bundle2884_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨218000000,187170000,221387175,205060392⟩ (four ⟨28,21,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates2884) := by decide +kernel
def bundle2884 := bundle2884_0

end NDCSGeneral.Q3.Fourteen
