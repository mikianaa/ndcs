import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid8
import NDCSGeneral.Q3.Pass14.Paid9

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form4312_0 := ((weave 87 0x6200000020000000000002 (weave 82 0xe000001c0000000 (restrictTo bundle4188 ⟨4,3,1,2⟩ ⟨1,1,3,5⟩) (restrictTo bundle1813 ⟨4,3,1,2⟩ ⟨1,1,3,5⟩)) (weave 5 0x1 (restrictTo bundle3358 ⟨4,3,1,2⟩ ⟨1,1,3,5⟩) (restrictTo lastList ⟨4,3,1,2⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle8230 ⟨4,3,1,2⟩ ⟨1,1,5,3⟩))
theorem correct4312_0 : (form4312_0 == (((book ⟨4,3,1,2⟩).drop 0).take 117)) = true := by
  decide +kernel
theorem section4312_0 (endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨4,3,1,2⟩).drop 0).take 117) := by
  have a : Settled ⟨2,4,6,6⟩ form4312_0 := (settle_cat (woven 87 0x6200000020000000000002 (woven 82 0xe000001c0000000 (restricted ⟨4,3,1,2⟩ ⟨1,1,3,5⟩ paid4188) (restricted ⟨4,3,1,2⟩ ⟨1,1,3,5⟩ paid1813)) (woven 5 0x1 (restricted ⟨4,3,1,2⟩ ⟨1,1,3,5⟩ paid3358) (restricted ⟨4,3,1,2⟩ ⟨1,1,3,5⟩ endPaid))) (restricted ⟨4,3,1,2⟩ ⟨1,1,5,3⟩ paid8230))
  exact compare_books correct4312_0 a

end NDCSGeneral.Q3.Fourteen
