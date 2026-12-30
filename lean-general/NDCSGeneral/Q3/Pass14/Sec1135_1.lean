import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid5

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1135_1 := (weave 811 0x200003100001c0000003100001c100001880000ec4000074400007c400006200003e880000f880000e880000f880000e0000000880000f080000a0000000880000e0000000880000e0000000080000e0000000040000700000000000000000000000000000 (weave 720 0x7fffff0000006041bfffffffffffffffffffffffffffffffefff8000007fffffffffffffffffffffffffffffffffffffffffffffffcc3ffffffffffffffffffffffffffffff (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨1,1,4,4⟩) (restrictTo bundle5336 ⟨1,1,3,5⟩ ⟨1,1,4,4⟩)) (weave 91 0x40020018e018e31c6331888 (restrictTo bundle4671 ⟨1,1,3,5⟩ ⟨1,1,4,4⟩) (restrictTo bundle759 ⟨1,1,3,5⟩ ⟨1,1,4,4⟩)))
theorem correct1135_1 : (form1135_1 == (((book ⟨1,1,3,5⟩).drop 1081).take 811)) = true := by
  decide +kernel
theorem section1135_1 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,1,3,5⟩).drop 1081).take 811) := by
  have a : Settled ⟨2,4,6,6⟩ form1135_1 := (woven 811 0x200003100001c0000003100001c100001880000ec4000074400007c400006200003e880000f880000e880000f880000e0000000880000f080000a0000000880000e0000000880000e0000000080000e0000000040000700000000000000000000000000000 (woven 720 0x7fffff0000006041bfffffffffffffffffffffffffffffffefff8000007fffffffffffffffffffffffffffffffffffffffffffffffcc3ffffffffffffffffffffffffffffff (restricted ⟨1,1,3,5⟩ ⟨1,1,4,4⟩ Twelve.resolved_ok) (restricted ⟨1,1,3,5⟩ ⟨1,1,4,4⟩ paid5336)) (woven 91 0x40020018e018e31c6331888 (restricted ⟨1,1,3,5⟩ ⟨1,1,4,4⟩ paid4671) (restricted ⟨1,1,3,5⟩ ⟨1,1,4,4⟩ paid759)))
  exact compare_books correct1135_1 a

end NDCSGeneral.Q3.Fourteen
