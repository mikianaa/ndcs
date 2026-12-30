import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid7
import NDCSGeneral.Q3.Pass14.Paid8

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1333_0 := ((weave 308 0x4000040400004040000400000040400004040000400000040000004000000000000040000000 (restrictTo bundle16219 ⟨1,3,3,3⟩ ⟨1,1,3,5⟩) (weave 14 0x2a50 (restrictTo bundle559 ⟨1,3,3,3⟩ ⟨1,1,3,5⟩) (restrictTo bundle1424 ⟨1,3,3,3⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle7972 ⟨1,3,3,3⟩ ⟨1,1,5,3⟩))
theorem correct1333_0 : (form1333_0 == (((book ⟨1,3,3,3⟩).drop 0).take 367)) = true := by
  decide +kernel
theorem section1333_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,3,3,3⟩).drop 0).take 367) := by
  have a : Settled ⟨2,4,6,6⟩ form1333_0 := (settle_cat (woven 308 0x4000040400004040000400000040400004040000400000040000004000000000000040000000 (restricted ⟨1,3,3,3⟩ ⟨1,1,3,5⟩ paid16219) (woven 14 0x2a50 (restricted ⟨1,3,3,3⟩ ⟨1,1,3,5⟩ paid559) (restricted ⟨1,3,3,3⟩ ⟨1,1,3,5⟩ paid1424))) (restricted ⟨1,3,3,3⟩ ⟨1,1,5,3⟩ paid7972))
  exact compare_books correct1333_0 a

end NDCSGeneral.Q3.Fourteen
