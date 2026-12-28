import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid4

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form3313_0 := ((weave 196 0xf7e2000f7e2000f702000f702000f7a2000f702000f702000 (restrictTo bundle1655 ⟨3,3,1,3⟩ ⟨1,1,3,5⟩) (restrictTo bundle4887 ⟨3,3,1,3⟩ ⟨1,1,3,5⟩)) ++ (restrictTo bundle6122 ⟨3,3,1,3⟩ ⟨1,1,5,3⟩))
theorem correct3313_0 : (form3313_0 == (((book ⟨3,3,1,3⟩).drop 0).take 200)) = true := by
  decide +kernel
theorem section3313_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨3,3,1,3⟩).drop 0).take 200) := by
  have a : Settled ⟨2,4,6,6⟩ form3313_0 := (settle_cat (woven 196 0xf7e2000f7e2000f702000f702000f7a2000f702000f702000 (restricted ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ paid1655) (restricted ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ paid4887)) (restricted ⟨3,3,1,3⟩ ⟨1,1,5,3⟩ paid6122))
  exact compare_books correct3313_0 a

end NDCSGeneral.Q3.Fourteen
