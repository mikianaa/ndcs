import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid5
import NDCSGeneral.Q3.Pass14.Paid8
import NDCSGeneral.Q3.Pass14.Paid10

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form2422_0 := ((weave 281 0x1ee001bfee001bf880000f880000fee001bf880000f880000f880000e0000000880000e (restrictTo bundle3785 ⟨2,4,2,2⟩ ⟨1,1,3,5⟩) (weave 77 0x1fc07f01c71fc071c718 (restrictTo bundle1119 ⟨2,4,2,2⟩ ⟨1,1,3,5⟩) (restrictTo bundle3363 ⟨2,4,2,2⟩ ⟨1,1,3,5⟩))) ++ (weave 86 0x100001c100001c0000000 (restrictTo bundle9578 ⟨2,4,2,2⟩ ⟨1,1,5,3⟩) (weave 8 0x88 (restrictTo bundle1749 ⟨2,4,2,2⟩ ⟨1,1,5,3⟩) (restrictTo bundle2951 ⟨2,4,2,2⟩ ⟨1,1,5,3⟩))))
theorem correct2422_0 : (form2422_0 == (((book ⟨2,4,2,2⟩).drop 0).take 367)) = true := by
  decide +kernel
theorem section2422_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨2,4,2,2⟩).drop 0).take 367) := by
  have a : Settled ⟨2,4,6,6⟩ form2422_0 := (settle_cat (woven 281 0x1ee001bfee001bf880000f880000fee001bf880000f880000f880000e0000000880000e (restricted ⟨2,4,2,2⟩ ⟨1,1,3,5⟩ paid3785) (woven 77 0x1fc07f01c71fc071c718 (restricted ⟨2,4,2,2⟩ ⟨1,1,3,5⟩ paid1119) (restricted ⟨2,4,2,2⟩ ⟨1,1,3,5⟩ paid3363))) (woven 86 0x100001c100001c0000000 (restricted ⟨2,4,2,2⟩ ⟨1,1,5,3⟩ paid9578) (woven 8 0x88 (restricted ⟨2,4,2,2⟩ ⟨1,1,5,3⟩ paid1749) (restricted ⟨2,4,2,2⟩ ⟨1,1,5,3⟩ paid2951))))
  exact compare_books correct2422_0 a

end NDCSGeneral.Q3.Fourteen
