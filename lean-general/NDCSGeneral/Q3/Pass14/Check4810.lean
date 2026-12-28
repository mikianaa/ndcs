import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted4810 : good (four ⟨50,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room4810 : safe ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨50534,50369,39376,40000⟩ (four ⟨50,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates4810_0 : Prices := [(⟨1,1,3,5⟩,30032300549313065224300470000), (⟨2,1,3,4⟩,30052201331759500943887455625), (⟨2,2,2,4⟩,30091177506294990793388765000), (⟨3,1,3,3⟩,30140561970689698764169997500), (⟨3,2,2,3⟩,30120808169683138623313753750), (⟨3,3,1,3⟩,30172450636199460953251925625), (⟨3,4,1,2⟩,30171495009519160587878231875), (⟨3,5,1,1⟩,30247984097358721577461261250), (⟨4,2,2,2⟩,30220533506179927227554173125), (⟨4,3,1,2⟩,30208770793112718524098271250), (⟨4,4,1,1⟩,30282055563824736453665964375), (⟨5,3,1,1⟩,30317361021061389786741575625)]
theorem ratesOK4810_0 : rates4810_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨50534,50369,39376,40000⟩ (four ⟨50,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates4810 := rates4810_0
def bundle4810_0 : List Claim := [
⟨⟨1,1,4,4⟩,⟨1,1,3,5⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨2,1,3,4⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨2,2,2,4⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,1,3,3⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,2,2,3⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,4,1,2⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨3,5,1,1⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,2,2,2⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,3,1,2⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨4,4,1,1⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩,
⟨⟨1,1,4,4⟩,⟨5,3,1,1⟩,⟨3,5,1,1⟩,⟨none,none,none⟩⟩]
theorem bundleOK4810_0 : bundle4810_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ ⟨50534,50369,39376,40000⟩ (four ⟨50,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates4810) := by decide +kernel
def bundle4810 := bundle4810_0

end NDCSGeneral.Q3.Fourteen
