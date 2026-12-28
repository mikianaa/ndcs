import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid5

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form5311_0 := ((weave 140 0x47ff00047ff00047ff00047ff00047ff (restrictTo bundle6062 ⟨5,3,1,1⟩ ⟨1,1,3,5⟩) (restrictTo bundle3732 ⟨5,3,1,1⟩ ⟨1,1,3,5⟩)) ++ (restrictTo bundle8304 ⟨5,3,1,1⟩ ⟨1,1,5,3⟩))
theorem correct5311_0 : (form5311_0 == (((book ⟨5,3,1,1⟩).drop 0).take 142)) = true := by
  decide +kernel
theorem section5311_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨5,3,1,1⟩).drop 0).take 142) := by
  have a : Settled ⟨2,4,6,6⟩ form5311_0 := (settle_cat (woven 140 0x47ff00047ff00047ff00047ff00047ff (restricted ⟨5,3,1,1⟩ ⟨1,1,3,5⟩ paid6062) (restricted ⟨5,3,1,1⟩ ⟨1,1,3,5⟩ paid3732)) (restricted ⟨5,3,1,1⟩ ⟨1,1,5,3⟩ paid8304))
  exact compare_books correct5311_0 a

end NDCSGeneral.Q3.Fourteen
