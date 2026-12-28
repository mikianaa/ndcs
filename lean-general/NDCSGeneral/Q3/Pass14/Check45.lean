import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted45 : good (four ⟨44,50,20,20⟩ ⟨34,22,51,36⟩ ⟨40,40,60,59⟩ ⟨67,75,50,63⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room45 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1000000000000,976348667468,818928994364,982180527663⟩ (four ⟨44,50,20,20⟩ ⟨34,22,51,36⟩ ⟨40,40,60,59⟩ ⟨67,75,50,63⟩) := by decide +kernel
def rates45_0 : Prices := [(⟨3,3,1,3⟩,732566556099274444444473976601885040), (⟨4,3,1,2⟩,733333711821681000638133041453961110), (⟨5,3,1,1⟩,734573753298627540533296976477957055)]
theorem ratesOK45_0 : rates45_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1000000000000,976348667468,818928994364,982180527663⟩ (four ⟨44,50,20,20⟩ ⟨34,22,51,36⟩ ⟨40,40,60,59⟩ ⟨67,75,50,63⟩)) := by decide +kernel
def rates45 := rates45_0
def bundle45_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,3,5⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,4,4⟩),(some ⟨3,5,1,1⟩)⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨(some ⟨1,1,5,3⟩),(some ⟨1,1,5,3⟩),(some ⟨3,5,1,1⟩)⟩⟩]
theorem bundleOK45_0 : bundle45_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1000000000000,976348667468,818928994364,982180527663⟩ (four ⟨44,50,20,20⟩ ⟨34,22,51,36⟩ ⟨40,40,60,59⟩ ⟨67,75,50,63⟩) rates45) := by decide +kernel
def bundle45 := bundle45_0

end NDCSGeneral.Q3.Fourteen
