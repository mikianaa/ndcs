import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted6748 : good (four ⟨29,21,35,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room6748 : safe ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨4970400000,4933672240,4304607072,5240361063⟩ (four ⟨29,21,35,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates6748_0 : Prices := [(⟨4,3,1,2⟩,3644175511127747843845393123554375), (⟨4,4,1,1⟩,3641367492000138837101074329945625), (⟨5,3,1,1⟩,3648998873552423942935294220216250)]
theorem ratesOK6748_0 : rates6748_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨4970400000,4933672240,4304607072,5240361063⟩ (four ⟨29,21,35,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates6748 := rates6748_0
def bundle6748_0 : List Claim := [
⟨⟨2,1,3,4⟩,⟨4,3,1,2⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨3,5,1,1⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨4,4,1,1⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨5,3,1,1⟩),none,none⟩⟩]
theorem bundleOK6748_0 : bundle6748_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨4970400000,4933672240,4304607072,5240361063⟩ (four ⟨29,21,35,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates6748) := by decide +kernel
def bundle6748 := bundle6748_0

end NDCSGeneral.Q3.Fourteen
