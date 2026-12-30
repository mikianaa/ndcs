import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid6
import NDCSGeneral.Q3.Pass14.Paid7

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form2323_0 := ((weave 196 0x4700005440000544000044400004440000544000044400004 (restrictTo bundle4348 ⟨2,3,2,3⟩ ⟨1,1,3,5⟩) (weave 26 0x3324c9 (restrictTo bundle13292 ⟨2,3,2,3⟩ ⟨1,1,3,5⟩) (restrictTo bundle1070 ⟨2,3,2,3⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle8476 ⟨2,3,2,3⟩ ⟨1,1,5,3⟩))
theorem correct2323_0 : (form2323_0 == (((book ⟨2,3,2,3⟩).drop 0).take 311)) = true := by
  decide +kernel
theorem section2323_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨2,3,2,3⟩).drop 0).take 311) := by
  have a : Settled ⟨2,4,6,6⟩ form2323_0 := (settle_cat (woven 196 0x4700005440000544000044400004440000544000044400004 (restricted ⟨2,3,2,3⟩ ⟨1,1,3,5⟩ paid4348) (woven 26 0x3324c9 (restricted ⟨2,3,2,3⟩ ⟨1,1,3,5⟩ paid13292) (restricted ⟨2,3,2,3⟩ ⟨1,1,3,5⟩ paid1070))) (restricted ⟨2,3,2,3⟩ ⟨1,1,5,3⟩ paid8476))
  exact compare_books correct2323_0 a

end NDCSGeneral.Q3.Fourteen
