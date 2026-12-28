import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1767 : good (four ⟨28,22,50,32⟩ ⟨50,56,30,25⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1767 : safe ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨4049850000,3849417950,3701829033,3338747640⟩ (four ⟨28,22,50,32⟩ ⟨50,56,30,25⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1767_0 : Prices := [(⟨3,5,1,1⟩,2723062715832144353639986801385000), (⟨4,4,1,1⟩,2724844419285218592949714307990000), (⟨5,3,1,1⟩,2726923208987549158470669606235000)]
theorem ratesOK1767_0 : rates1767_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨4049850000,3849417950,3701829033,3338747640⟩ (four ⟨28,22,50,32⟩ ⟨50,56,30,25⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1767 := rates1767_0
def bundle1767_0 : List Claim := [
⟨⟨1,2,3,4⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨1,2,3,4⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩]
theorem bundleOK1767_0 : bundle1767_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ ⟨4049850000,3849417950,3701829033,3338747640⟩ (four ⟨28,22,50,32⟩ ⟨50,56,30,25⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1767) := by decide +kernel
def bundle1767 := bundle1767_0

end NDCSGeneral.Q3.Fourteen
