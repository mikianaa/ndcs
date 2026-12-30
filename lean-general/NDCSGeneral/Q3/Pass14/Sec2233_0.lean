import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid5
import NDCSGeneral.Q3.Pass14.Paid10

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form2233_0 := (weave 28 0x4 (restrictTo bundle4842 ⟨2,2,3,3⟩ ⟨1,1,3,5⟩) (restrictTo bundle8364 ⟨2,2,3,3⟩ ⟨1,1,3,5⟩))
theorem correct2233_0 : (form2233_0 == (((book ⟨2,2,3,3⟩).drop 0).take 28)) = true := by
  decide +kernel
theorem section2233_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨2,2,3,3⟩).drop 0).take 28) := by
  have a : Settled ⟨2,4,6,6⟩ form2233_0 := (woven 28 0x4 (restricted ⟨2,2,3,3⟩ ⟨1,1,3,5⟩ paid4842) (restricted ⟨2,2,3,3⟩ ⟨1,1,3,5⟩ paid8364))
  exact compare_books correct2233_0 a

end NDCSGeneral.Q3.Fourteen
