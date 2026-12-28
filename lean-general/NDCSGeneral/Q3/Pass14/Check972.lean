import NDCSGeneral.Q3.Pass14.Shared

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
theorem permitted972 : good (four ⟨33,23,50,30⟩ ⟨38,38,43,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel
theorem room972 : safe ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2545219700,2308087840,2631481281,2740056000⟩ (four ⟨33,23,50,30⟩ ⟨38,38,43,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by decide +kernel
def rates972_0 : Prices := [(⟨1,1,3,5⟩,1827521291900719450056594476694500), (⟨3,4,1,2⟩,1827634962824289949900274422945875), (⟨4,2,2,2⟩,1827784387376993370028492661672500), (⟨4,3,1,2⟩,1829982935031841559296878893627875), (⟨4,4,1,1⟩,1830017883737241743835009709062250), (⟨5,3,1,1⟩,1832027715621337562147333239239625)]
theorem ratesOK972_0 : rates972_0.all (checkLate ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2545219700,2308087840,2631481281,2740056000⟩ (four ⟨33,23,50,30⟩ ⟨38,38,43,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) := by decide +kernel
def rates972 := rates972_0
def bundle972_0 : List Claim := [
⟨⟨1,1,3,5⟩,⟨1,1,3,5⟩,⟨1,1,5,3⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨3,4,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,2,2,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,3,1,2⟩,⟨1,1,5,3⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨4,4,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,2,3,4⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,2,4,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨1,3,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨2,2,2,4⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨2,2,3,3⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨2,2,4,2⟩),none,none⟩⟩,
⟨⟨1,1,3,5⟩,⟨5,3,1,1⟩,⟨1,1,5,3⟩,⟨(some ⟨3,1,3,3⟩),none,none⟩⟩]
theorem bundleOK972_0 : bundle972_0.all (checkOne ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2545219700,2308087840,2631481281,2740056000⟩ (four ⟨33,23,50,30⟩ ⟨38,38,43,43⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) rates972) := by decide +kernel
def bundle972 := bundle972_0

end NDCSGeneral.Q3.Fourteen
