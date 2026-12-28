import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid2
import NDCSGeneral.Q3.Pass14.Paid3
import NDCSGeneral.Q3.Pass14.Paid5
import NDCSGeneral.Q3.Pass14.Paid6
import NDCSGeneral.Q3.Pass14.Paid9
import NDCSGeneral.Q3.Pass14.Paid10

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form3511_1 := (((((((weave 90 0xc41c7ff0 (weave 73 0xfff7 (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨1,1,4,4⟩) (restrictTo bundle3438 ⟨3,5,1,1⟩ ⟨1,1,4,4⟩)) (weave 17 0x3fff (restrictTo bundle2031 ⟨3,5,1,1⟩ ⟨1,1,4,4⟩) (restrictTo bundle1177 ⟨3,5,1,1⟩ ⟨1,1,4,4⟩))) ++ (weave 413 0x10018c700000c400000ff0200000000de38000062000007f810000000000100000000000031c00000000000400000040000000 (weave 364 0xffc72000003800001ffffffffdc800027800001ffffffb810000000000000000600007f702001ee040031c00007 (weave 244 0xfffffffffffffffffffffffc0000000000000000000000fffffffffffffff (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (restrictTo bundle1068 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩)) (weave 120 0xf703f1ffffee00ff1ffffdc7c8c800 (restrictTo bundle11064 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (weave 75 0xfffffc07fffff81c0 (restrictTo bundle2031 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (restrictTo bundle4724 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩)))) (weave 49 0x1000006000003 (weave 44 0xc0001800000 (restrictTo bundle375 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (restrictTo bundle979 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩)) (weave 5 0x1c (restrictTo bundle2084 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (weave 3 0x3 (restrictTo bundle2078 ⟨3,5,1,1⟩ ⟨1,1,5,3⟩) (restrictTo lastList ⟨3,5,1,1⟩ ⟨1,1,5,3⟩)))))) ++ (weave 5 0x2 (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨1,2,3,4⟩) (restrictTo Thirteen.added ⟨3,5,1,1⟩ ⟨1,2,3,4⟩))) ++ (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨1,2,4,3⟩)) ++ (weave 5 0x2 (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨2,1,3,4⟩) (restrictTo Thirteen.added ⟨3,5,1,1⟩ ⟨2,1,3,4⟩))) ++ (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨2,1,4,3⟩)) ++ (weave 3 0x1 (restrictTo Twelve.resolved ⟨3,5,1,1⟩ ⟨2,2,2,4⟩) (restrictTo Thirteen.added ⟨3,5,1,1⟩ ⟨2,2,2,4⟩)))
theorem correct3511_1 : (form3511_1 == (((book ⟨3,5,1,1⟩).drop 1394).take 520)) = true := by
  decide +kernel
theorem section3511_1 (endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨3,5,1,1⟩).drop 1394).take 520) := by
  have a : Settled ⟨2,4,6,6⟩ form3511_1 := (settle_cat (settle_cat (settle_cat (settle_cat (settle_cat (settle_cat (woven 90 0xc41c7ff0 (woven 73 0xfff7 (restricted ⟨3,5,1,1⟩ ⟨1,1,4,4⟩ Twelve.resolved_ok) (restricted ⟨3,5,1,1⟩ ⟨1,1,4,4⟩ paid3438)) (woven 17 0x3fff (restricted ⟨3,5,1,1⟩ ⟨1,1,4,4⟩ paid2031) (restricted ⟨3,5,1,1⟩ ⟨1,1,4,4⟩ paid1177))) (woven 413 0x10018c700000c400000ff0200000000de38000062000007f810000000000100000000000031c00000000000400000040000000 (woven 364 0xffc72000003800001ffffffffdc800027800001ffffffb810000000000000000600007f702001ee040031c00007 (woven 244 0xfffffffffffffffffffffffc0000000000000000000000fffffffffffffff (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ Twelve.resolved_ok) (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid1068)) (woven 120 0xf703f1ffffee00ff1ffffdc7c8c800 (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid11064) (woven 75 0xfffffc07fffff81c0 (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid2031) (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid4724)))) (woven 49 0x1000006000003 (woven 44 0xc0001800000 (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid375) (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid979)) (woven 5 0x1c (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid2084) (woven 3 0x3 (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ paid2078) (restricted ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ endPaid)))))) (woven 5 0x2 (restricted ⟨3,5,1,1⟩ ⟨1,2,3,4⟩ Twelve.resolved_ok) (restricted ⟨3,5,1,1⟩ ⟨1,2,3,4⟩ Thirteen.added_ok))) (restricted ⟨3,5,1,1⟩ ⟨1,2,4,3⟩ Twelve.resolved_ok)) (woven 5 0x2 (restricted ⟨3,5,1,1⟩ ⟨2,1,3,4⟩ Twelve.resolved_ok) (restricted ⟨3,5,1,1⟩ ⟨2,1,3,4⟩ Thirteen.added_ok))) (restricted ⟨3,5,1,1⟩ ⟨2,1,4,3⟩ Twelve.resolved_ok)) (woven 3 0x1 (restricted ⟨3,5,1,1⟩ ⟨2,2,2,4⟩ Twelve.resolved_ok) (restricted ⟨3,5,1,1⟩ ⟨2,2,2,4⟩ Thirteen.added_ok)))
  exact compare_books correct3511_1 a

end NDCSGeneral.Q3.Fourteen
