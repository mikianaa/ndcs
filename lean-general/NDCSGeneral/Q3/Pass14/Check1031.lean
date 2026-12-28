import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted1031 : good (four ⟨20,20,30,50⟩ ⟨31,20,50,54⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room1031 : safe ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨586032000,644960000,508502588,626240175⟩ (four ⟨20,20,30,50⟩ ⟨31,20,50,54⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates1031_0 : Prices := [(⟨1,3,3,3⟩,456514672448442703451132281283750), (⟨2,2,2,4⟩,457206384568877784779181701303750), (⟨2,2,3,3⟩,456971317634422612060612495891250), (⟨2,3,2,3⟩,457600632552229578455698052884375), (⟨3,1,3,3⟩,457453908004775609520557470529375), (⟨3,2,2,3⟩,458044838505435757598723461193125), (⟨4,2,2,2⟩,458978319125142812078306792933125)]
theorem ratesOK1031_0 : rates1031_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨586032000,644960000,508502588,626240175⟩ (four ⟨20,20,30,50⟩ ⟨31,20,50,54⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates1031 := rates1031_0
def bundle1031_0 : List Claim := [
⟨⟨3,5,1,1⟩,⟨1,3,3,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨2,2,2,4⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨2,2,3,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨2,3,2,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,1,3,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨3,2,2,3⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨3,5,1,1⟩,⟨4,2,2,2⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK1031_0 : bundle1031_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨586032000,644960000,508502588,626240175⟩ (four ⟨20,20,30,50⟩ ⟨31,20,50,54⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates1031) := by decide +kernel
def bundle1031 := bundle1031_0

end NDCSGeneral.Q3.Fourteen
