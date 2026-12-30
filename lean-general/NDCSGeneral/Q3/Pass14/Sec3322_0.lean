import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid6

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form3322_0 := (weave 56 0x5df00004df (restrictTo bundle11687 ⟨3,3,2,2⟩ ⟨1,1,3,5⟩) (restrictTo bundle12498 ⟨3,3,2,2⟩ ⟨1,1,3,5⟩))
theorem correct3322_0 : (form3322_0 == (((book ⟨3,3,2,2⟩).drop 0).take 56)) = true := by
  decide +kernel
theorem section3322_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨3,3,2,2⟩).drop 0).take 56) := by
  have a : Settled ⟨2,4,6,6⟩ form3322_0 := (woven 56 0x5df00004df (restricted ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ paid11687) (restricted ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ paid12498))
  exact compare_books correct3322_0 a

end NDCSGeneral.Q3.Fourteen
