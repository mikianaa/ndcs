import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted6122 : good (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room6122 : safe ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ ⟨200000,199980,177705,178222⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates6122_0 : Prices := [(⟨3,5,1,1⟩,135553244239572624032848571250), (⟨4,3,1,2⟩,135513456551641844737155123125), (⟨4,4,1,1⟩,135605473545362575865553252500), (⟨5,3,1,1⟩,135670495373528022876124623750)]
theorem ratesOK6122_0 : rates6122_0.all (checkLate ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ ⟨200000,199980,177705,178222⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates6122 := rates6122_0
def bundle6122_0 : List Claim := [
⟨⟨3,3,1,3⟩,⟨3,5,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨3,3,1,3⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨3,3,1,3⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩,
⟨⟨3,3,1,3⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨none,none,none⟩⟩]
theorem bundleOK6122_0 : bundle6122_0.all (checkOne ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ ⟨200000,199980,177705,178222⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates6122) := by decide +kernel
def bundle6122 := bundle6122_0

end NDCSGeneral.Q3.Fourteen
