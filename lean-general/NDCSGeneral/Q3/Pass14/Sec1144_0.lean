import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid7
import NDCSGeneral.Q3.Pass14.Paid8

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1144_0 := (((weave 532 0xf7e2000f7a2000f7a2000f782000f7a2000f782000f702000f702000f702000f702000f702000c702000c702000c702000c702000c702000c702000c702000c702000 (restrictTo bundle2092 ⟨1,1,4,4⟩ ⟨1,1,3,5⟩) (restrictTo bundle2275 ⟨1,1,4,4⟩ ⟨1,1,3,5⟩)) ++ (weave 333 0x1880000d100001d100001a20000382000030400000000000000000000000000000000000000000000000 (restrictTo bundle6634 ⟨1,1,4,4⟩ ⟨1,1,5,3⟩) (weave 23 0x701808 (restrictTo bundle2320 ⟨1,1,4,4⟩ ⟨1,1,5,3⟩) (restrictTo bundle1225 ⟨1,1,4,4⟩ ⟨1,1,5,3⟩)))) ++ (restrictTo bundle4810 ⟨1,1,4,4⟩ ⟨3,5,1,1⟩))
theorem correct1144_0 : (form1144_0 == (((book ⟨1,1,4,4⟩).drop 0).take 877)) = true := by
  decide +kernel
theorem section1144_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,1,4,4⟩).drop 0).take 877) := by
  have a : Settled ⟨2,4,6,6⟩ form1144_0 := (settle_cat (settle_cat (woven 532 0xf7e2000f7a2000f7a2000f782000f7a2000f782000f702000f702000f702000f702000f702000c702000c702000c702000c702000c702000c702000c702000c702000 (restricted ⟨1,1,4,4⟩ ⟨1,1,3,5⟩ paid2092) (restricted ⟨1,1,4,4⟩ ⟨1,1,3,5⟩ paid2275)) (woven 333 0x1880000d100001d100001a20000382000030400000000000000000000000000000000000000000000000 (restricted ⟨1,1,4,4⟩ ⟨1,1,5,3⟩ paid6634) (woven 23 0x701808 (restricted ⟨1,1,4,4⟩ ⟨1,1,5,3⟩ paid2320) (restricted ⟨1,1,4,4⟩ ⟨1,1,5,3⟩ paid1225)))) (restricted ⟨1,1,4,4⟩ ⟨3,5,1,1⟩ paid4810))
  exact compare_books correct1144_0 a

end NDCSGeneral.Q3.Fourteen
