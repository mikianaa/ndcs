import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid6
import NDCSGeneral.Q3.Pass14.Paid7

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form2224_0 := ((weave 253 0x1880000f880000e880000c880000e0000001880000e0000000080000c0000000 (restrictTo bundle4235 ⟨2,2,2,4⟩ ⟨1,1,3,5⟩) (weave 30 0x38e331c4 (restrictTo bundle3306 ⟨2,2,2,4⟩ ⟨1,1,3,5⟩) (restrictTo bundle8464 ⟨2,2,2,4⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle3773 ⟨2,2,2,4⟩ ⟨1,1,5,3⟩))
theorem correct2224_0 : (form2224_0 == (((book ⟨2,2,2,4⟩).drop 0).take 313)) = true := by
  decide +kernel
theorem section2224_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨2,2,2,4⟩).drop 0).take 313) := by
  have a : Settled ⟨2,4,6,6⟩ form2224_0 := (settle_cat (woven 253 0x1880000f880000e880000c880000e0000001880000e0000000080000c0000000 (restricted ⟨2,2,2,4⟩ ⟨1,1,3,5⟩ paid4235) (woven 30 0x38e331c4 (restricted ⟨2,2,2,4⟩ ⟨1,1,3,5⟩ paid3306) (restricted ⟨2,2,2,4⟩ ⟨1,1,3,5⟩ paid8464))) (restricted ⟨2,2,2,4⟩ ⟨1,1,5,3⟩ paid3773))
  exact compare_books correct2224_0 a

end NDCSGeneral.Q3.Fourteen
