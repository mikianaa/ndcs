import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted3358 : good (four ⟨20,20,32,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room3358 : safe ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨6370000,6480642,4631055,5458453⟩ (four ⟨20,20,32,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates3358_0 : Prices := [(⟨4,4,1,1⟩,4532776004014398342044292868750), (⟨5,3,1,1⟩,4538025092397109810339157803750)]
theorem ratesOK3358_0 : rates3358_0.all (checkLate ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨6370000,6480642,4631055,5458453⟩ (four ⟨20,20,32,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates3358 := rates3358_0
def bundle3358_0 : List Claim := [
⟨⟨4,3,1,2⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨4,3,1,2⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK3358_0 : bundle3358_0.all (checkOne ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨6370000,6480642,4631055,5458453⟩ (four ⟨20,20,32,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates3358) := by decide +kernel
def bundle3358 := bundle3358_0

end NDCSGeneral.Q3.Fourteen
