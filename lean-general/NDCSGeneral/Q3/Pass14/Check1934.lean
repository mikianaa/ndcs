import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1934 : good (four ⟨60,50,20,20⟩ ⟨40,24,50,54⟩ ⟨40,30,56,60⟩ ⟨47,47,61,77⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1934 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨857418210773,711688829862,717170665901,1000000000000⟩ (four ⟨60,50,20,20⟩ ⟨40,24,50,54⟩ ⟨40,30,56,60⟩ ⟨47,47,61,77⟩) := by decide +kernel
def rates1934_0 : Prices := [(⟨3,3,1,3⟩,628593443689744352093547656524680725), (⟨4,3,1,2⟩,629229799854364170491405938023151700), (⟨5,3,1,1⟩,630035476084936016501757685111264875)]
theorem ratesOK1934_0 : rates1934_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨857418210773,711688829862,717170665901,1000000000000⟩ (four ⟨60,50,20,20⟩ ⟨40,24,50,54⟩ ⟨40,30,56,60⟩ ⟨47,47,61,77⟩)) := by decide +kernel
def rates1934 := rates1934_0
def bundle1934_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨1,1,3,5⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩)⟩⟩]
theorem bundleOK1934_0 : bundle1934_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨857418210773,711688829862,717170665901,1000000000000⟩ (four ⟨60,50,20,20⟩ ⟨40,24,50,54⟩ ⟨40,30,56,60⟩ ⟨47,47,61,77⟩) rates1934) := by decide +kernel
def bundle1934 := bundle1934_0

end NDCSGeneral.Q3.Fourteen
