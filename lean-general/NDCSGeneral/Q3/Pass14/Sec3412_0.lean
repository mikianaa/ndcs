import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid5
import NDCSGeneral.Q3.Pass14.Paid6
import NDCSGeneral.Q3.Pass14.Paid7

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form3412_0 := (((weave 311 0x7b8006fe380003e200003e2000038200000e200003e200003e2000038200000800000000000000 (weave 255 0x399fb99ffb000dec00378c0001ef99ffb000dec0037ec0037e380003e38006ff (restrictTo bundle12979 ⟨3,4,1,2⟩ ⟨1,1,3,5⟩) (restrictTo bundle4596 ⟨3,4,1,2⟩ ⟨1,1,3,5⟩)) (weave 56 0x1fc1c71d1c71d (restrictTo bundle2993 ⟨3,4,1,2⟩ ⟨1,1,3,5⟩) (restrictTo bundle1062 ⟨3,4,1,2⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle12979 ⟨3,4,1,2⟩ ⟨1,1,4,4⟩)) ++ (weave 309 0x880000d100001f100001c100001c000001d880000e080000e080000e000000000000000000000 (weave 273 0x1df32fffe7dfef99ffec0037ee001bef99ffec0037ec0037c700007f7000dfc700007 (restrictTo bundle12979 ⟨3,4,1,2⟩ ⟨1,1,5,3⟩) (restrictTo bundle7266 ⟨3,4,1,2⟩ ⟨1,1,5,3⟩)) (weave 36 0xc07103888 (restrictTo bundle5039 ⟨3,4,1,2⟩ ⟨1,1,5,3⟩) (restrictTo bundle1032 ⟨3,4,1,2⟩ ⟨1,1,5,3⟩))))
theorem correct3412_0 : (form3412_0 == (((book ⟨3,4,1,2⟩).drop 0).take 623)) = true := by
  decide +kernel
theorem section3412_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨3,4,1,2⟩).drop 0).take 623) := by
  have a : Settled ⟨2,4,6,6⟩ form3412_0 := (settle_cat (settle_cat (woven 311 0x7b8006fe380003e200003e2000038200000e200003e200003e2000038200000800000000000000 (woven 255 0x399fb99ffb000dec00378c0001ef99ffb000dec0037ec0037e380003e38006ff (restricted ⟨3,4,1,2⟩ ⟨1,1,3,5⟩ paid12979) (restricted ⟨3,4,1,2⟩ ⟨1,1,3,5⟩ paid4596)) (woven 56 0x1fc1c71d1c71d (restricted ⟨3,4,1,2⟩ ⟨1,1,3,5⟩ paid2993) (restricted ⟨3,4,1,2⟩ ⟨1,1,3,5⟩ paid1062))) (restricted ⟨3,4,1,2⟩ ⟨1,1,4,4⟩ paid12979)) (woven 309 0x880000d100001f100001c100001c000001d880000e080000e080000e000000000000000000000 (woven 273 0x1df32fffe7dfef99ffec0037ee001bef99ffec0037ec0037c700007f7000dfc700007 (restricted ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ paid12979) (restricted ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ paid7266)) (woven 36 0xc07103888 (restricted ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ paid5039) (restricted ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ paid1032))))
  exact compare_books correct3412_0 a

end NDCSGeneral.Q3.Fourteen
