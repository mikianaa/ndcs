import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid8

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form2134_0 := ((weave 225 0x1880000e880000e000000008000000000000000000000000000000000 (restrictTo bundle3523 ⟨2,1,3,4⟩ ⟨1,1,3,5⟩) (weave 12 0x1ce (restrictTo bundle6748 ⟨2,1,3,4⟩ ⟨1,1,3,5⟩) (restrictTo bundle10763 ⟨2,1,3,4⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle2884 ⟨2,1,3,4⟩ ⟨1,1,5,3⟩))
theorem correct2134_0 : (form2134_0 == (((book ⟨2,1,3,4⟩).drop 0).take 231)) = true := by
  decide +kernel
theorem section2134_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨2,1,3,4⟩).drop 0).take 231) := by
  have a : Settled ⟨2,4,6,6⟩ form2134_0 := (settle_cat (woven 225 0x1880000e880000e000000008000000000000000000000000000000000 (restricted ⟨2,1,3,4⟩ ⟨1,1,3,5⟩ paid3523) (woven 12 0x1ce (restricted ⟨2,1,3,4⟩ ⟨1,1,3,5⟩ paid6748) (restricted ⟨2,1,3,4⟩ ⟨1,1,3,5⟩ paid10763))) (restricted ⟨2,1,3,4⟩ ⟨1,1,5,3⟩ paid2884))
  exact compare_books correct2134_0 a

end NDCSGeneral.Q3.Fourteen
