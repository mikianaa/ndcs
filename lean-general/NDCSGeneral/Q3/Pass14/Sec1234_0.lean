import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid1
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid4
import NDCSGeneral.Q3.Pass14.Paid9
import NDCSGeneral.Q3.Pass14.Paid10

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1234_0 := ((((weave 476 0xf7a20dff7a00dff7000dff7000dfc700007f7a00dff7000dff7000dff7000dfc700007c7000dfc400007c400007c700007c400007c400007c400007 (restrictTo bundle9564 ⟨1,2,3,4⟩ ⟨1,1,3,5⟩) (weave 185 0x70007001c007050007001c00700141401c514145145 (restrictTo bundle1211 ⟨1,2,3,4⟩ ⟨1,1,3,5⟩) (restrictTo bundle5242 ⟨1,2,3,4⟩ ⟨1,1,3,5⟩))) ++ (restrictTo bundle9564 ⟨1,2,3,4⟩ ⟨1,1,4,4⟩)) ++ (weave 367 0x2000000000000040000000000000000000020000004000000000000000000000000000000000000000000000000 (weave 363 0x7ba20ffee04bbfee8837ff812eff8e0000fee8037ff025dff7000df8e0409fe380003fb8006fc700007f1c0001f (restrictTo bundle9564 ⟨1,2,3,4⟩ ⟨1,1,5,3⟩) (restrictTo bundle1636 ⟨1,2,3,4⟩ ⟨1,1,5,3⟩)) (weave 4 0x1 (restrictTo bundle1767 ⟨1,2,3,4⟩ ⟨1,1,5,3⟩) (restrictTo bundle1712 ⟨1,2,3,4⟩ ⟨1,1,5,3⟩)))) ++ (restrictTo bundle7102 ⟨1,2,3,4⟩ ⟨3,5,1,1⟩))
theorem correct1234_0 : (form1234_0 == (((book ⟨1,2,3,4⟩).drop 0).take 850)) = true := by
  decide +kernel
theorem section1234_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,2,3,4⟩).drop 0).take 850) := by
  have a : Settled ⟨2,4,6,6⟩ form1234_0 := (settle_cat (settle_cat (settle_cat (woven 476 0xf7a20dff7a00dff7000dff7000dfc700007f7a00dff7000dff7000dff7000dfc700007c7000dfc400007c400007c700007c400007c400007c400007 (restricted ⟨1,2,3,4⟩ ⟨1,1,3,5⟩ paid9564) (woven 185 0x70007001c007050007001c00700141401c514145145 (restricted ⟨1,2,3,4⟩ ⟨1,1,3,5⟩ paid1211) (restricted ⟨1,2,3,4⟩ ⟨1,1,3,5⟩ paid5242))) (restricted ⟨1,2,3,4⟩ ⟨1,1,4,4⟩ paid9564)) (woven 367 0x2000000000000040000000000000000000020000004000000000000000000000000000000000000000000000000 (woven 363 0x7ba20ffee04bbfee8837ff812eff8e0000fee8037ff025dff7000df8e0409fe380003fb8006fc700007f1c0001f (restricted ⟨1,2,3,4⟩ ⟨1,1,5,3⟩ paid9564) (restricted ⟨1,2,3,4⟩ ⟨1,1,5,3⟩ paid1636)) (woven 4 0x1 (restricted ⟨1,2,3,4⟩ ⟨1,1,5,3⟩ paid1767) (restricted ⟨1,2,3,4⟩ ⟨1,1,5,3⟩ paid1712)))) (restricted ⟨1,2,3,4⟩ ⟨3,5,1,1⟩ paid7102))
  exact compare_books correct1234_0 a

end NDCSGeneral.Q3.Fourteen
