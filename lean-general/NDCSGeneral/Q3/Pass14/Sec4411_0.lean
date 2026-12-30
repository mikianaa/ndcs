import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid5
import NDCSGeneral.Q3.Pass14.Paid6

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form4411_0 := ((weave 198 0x3dc00003dc0000310000001000003100000310000020000000 (weave 173 0xdf0006f800001c000003800037c00000e0000000 (restrictTo bundle7839 ⟨4,4,1,1⟩ ⟨1,1,3,5⟩) (restrictTo bundle7574 ⟨4,4,1,1⟩ ⟨1,1,3,5⟩)) (weave 25 0x1 (restrictTo bundle1306 ⟨4,4,1,1⟩ ⟨1,1,3,5⟩) (restrictTo lastList ⟨4,4,1,1⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle5816 ⟨4,4,1,1⟩ ⟨1,1,5,3⟩))
theorem correct4411_0 : (form4411_0 == (((book ⟨4,4,1,1⟩).drop 0).take 228)) = true := by
  decide +kernel
theorem section4411_0 (endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨4,4,1,1⟩).drop 0).take 228) := by
  have a : Settled ⟨2,4,6,6⟩ form4411_0 := (settle_cat (woven 198 0x3dc00003dc0000310000001000003100000310000020000000 (woven 173 0xdf0006f800001c000003800037c00000e0000000 (restricted ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ paid7839) (restricted ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ paid7574)) (woven 25 0x1 (restricted ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ paid1306) (restricted ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ endPaid))) (restricted ⟨4,4,1,1⟩ ⟨1,1,5,3⟩ paid5816))
  exact compare_books correct4411_0 a

end NDCSGeneral.Q3.Fourteen
