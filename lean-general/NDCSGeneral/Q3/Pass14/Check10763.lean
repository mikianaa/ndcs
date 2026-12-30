import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted10763 : good (four ⟨28,24,31,50⟩ ⟨37,30,50,55⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room10763 : safe ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨24136200000,20879286219,23620282630,30002708043⟩ (four ⟨28,24,31,50⟩ ⟨37,30,50,55⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates10763_0 : Prices := [(⟨4,4,1,1⟩,17728043723553508160107953058916750), (⟨5,3,1,1⟩,17731931988309535245543264232997750)]
theorem ratesOK10763_0 : rates10763_0.all (checkLate ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨24136200000,20879286219,23620282630,30002708043⟩ (four ⟨28,24,31,50⟩ ⟨37,30,50,55⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates10763 := rates10763_0
def bundle10763_0 : List Claim := [
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨4,4,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,3,5⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,4,4⟩),none,none⟩⟩,
⟨⟨2,1,3,4⟩,⟨5,3,1,1⟩,⟨1,1,3,5⟩,⟨(some ⟨1,1,5,3⟩),none,none⟩⟩]
theorem bundleOK10763_0 : bundle10763_0.all (checkOne ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ ⟨24136200000,20879286219,23620282630,30002708043⟩ (four ⟨28,24,31,50⟩ ⟨37,30,50,55⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates10763) := by decide +kernel
def bundle10763 := bundle10763_0

end NDCSGeneral.Q3.Fourteen
