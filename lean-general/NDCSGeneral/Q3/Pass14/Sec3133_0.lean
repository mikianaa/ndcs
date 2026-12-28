import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid6
import NDCSGeneral.Q3.Pass14.Paid8

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form3133_0 := (weave 28 0xc702000 (restrictTo bundle15437 ⟨3,1,3,3⟩ ⟨1,1,3,5⟩) (restrictTo bundle1402 ⟨3,1,3,3⟩ ⟨1,1,3,5⟩))
theorem correct3133_0 : (form3133_0 == (((book ⟨3,1,3,3⟩).drop 0).take 28)) = true := by
  decide +kernel
theorem section3133_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨3,1,3,3⟩).drop 0).take 28) := by
  have a : Settled ⟨2,4,6,6⟩ form3133_0 := (woven 28 0xc702000 (restricted ⟨3,1,3,3⟩ ⟨1,1,3,5⟩ paid15437) (restricted ⟨3,1,3,3⟩ ⟨1,1,3,5⟩ paid1402))
  exact compare_books correct3133_0 a

end NDCSGeneral.Q3.Fourteen
