import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid3

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1135_5 := (((((restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨4,2,2,2⟩) ++ (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨4,3,1,2⟩)) ++ (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨4,3,2,1⟩)) ++ (weave 324 0x440000700000012200003e200003800000000000002040000702000039c080000f0000000f0000000 (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨4,4,1,1⟩) (weave 38 0x3ff81ffffd (restrictTo Thirteen.added ⟨1,1,3,5⟩ ⟨4,4,1,1⟩) (restrictTo bundle5027 ⟨1,1,3,5⟩ ⟨4,4,1,1⟩)))) ++ (weave 16 0x115f (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨5,3,1,1⟩) (weave 8 0x3f (restrictTo bundle5027 ⟨1,1,3,5⟩ ⟨5,3,1,1⟩) (restrictTo bundle2238 ⟨1,1,3,5⟩ ⟨5,3,1,1⟩))))
theorem correct1135_5 : (form1135_5 == (((book ⟨1,1,3,5⟩).drop 9753).take 355)) = true := by
  decide +kernel
theorem section1135_5 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,1,3,5⟩).drop 9753).take 355) := by
  have a : Settled ⟨2,4,6,6⟩ form1135_5 := (settle_cat (settle_cat (settle_cat (settle_cat (restricted ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ Twelve.resolved_ok) (restricted ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ Twelve.resolved_ok)) (restricted ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ Twelve.resolved_ok)) (woven 324 0x440000700000012200003e200003800000000000002040000702000039c080000f0000000f0000000 (restricted ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ Twelve.resolved_ok) (woven 38 0x3ff81ffffd (restricted ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ Thirteen.added_ok) (restricted ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ paid5027)))) (woven 16 0x115f (restricted ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ Twelve.resolved_ok) (woven 8 0x3f (restricted ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ paid5027) (restricted ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ paid2238))))
  exact compare_books correct1135_5 a

end NDCSGeneral.Q3.Fourteen
