import NDCSGeneral.Q3.Pass14.Sections
import NDCSGeneral.Q3.Pass14.Paid0
import NDCSGeneral.Q3.Pass14.Paid10

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000

def form1135_0 := (weave 1081 0x18f7024df00001ff7fbfe880000f880000fffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffeffffffffffff7a40ffffe65ffffffffff7a00ffffe60ffffe60fff7200dff7a60fff7000dff7200dff7a60ff (weave 228 0xfffffffffffff7fffffffffffffffffffffffffffffffffffffffffff (restrictTo Twelve.resolved ⟨1,1,3,5⟩ ⟨1,1,3,5⟩) (weave 227 0x1fffffffffffffffffffffffff (restrictTo Thirteen.added ⟨1,1,3,5⟩ ⟨1,1,3,5⟩) (restrictTo bundle5336 ⟨1,1,3,5⟩ ⟨1,1,3,5⟩))) (weave 853 0x1ffff8200000003fffffffff98000000000ffe2000fffffffffc60000000003ff88000000000003df88003ff8c003de88003df880000000007ff10007bd10007bf10007bd4001ef04001ef08003de08003fc00f78801ef44001fe00f78807b8403f807f900fe03f807f900 (restrictTo bundle2019 ⟨1,1,3,5⟩ ⟨1,1,3,5⟩) (weave 330 0x800000000000000000000000000000000000000000000000000000000000000000000000000000 (restrictTo bundle2511 ⟨1,1,3,5⟩ ⟨1,1,3,5⟩) (restrictTo bundle5156 ⟨1,1,3,5⟩ ⟨1,1,3,5⟩))))
theorem correct1135_0 : (form1135_0 == (((book ⟨1,1,3,5⟩).drop 0).take 1081)) = true := by
  decide +kernel
theorem section1135_0 (_endPaid : Settled ⟨2,4,6,6⟩ lastList) :
    Settled ⟨2,4,6,6⟩ (((book ⟨1,1,3,5⟩).drop 0).take 1081) := by
  have a : Settled ⟨2,4,6,6⟩ form1135_0 := (woven 1081 0x18f7024df00001ff7fbfe880000f880000fffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000013ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ffffffffffffeffffffffffff7a40ffffe65ffffffffff7a00ffffe60ffffe60fff7200dff7a60fff7000dff7200dff7a60ff (woven 228 0xfffffffffffff7fffffffffffffffffffffffffffffffffffffffffff (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ Twelve.resolved_ok) (woven 227 0x1fffffffffffffffffffffffff (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ Thirteen.added_ok) (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ paid5336))) (woven 853 0x1ffff8200000003fffffffff98000000000ffe2000fffffffffc60000000003ff88000000000003df88003ff8c003de88003df880000000007ff10007bd10007bf10007bd4001ef04001ef08003de08003fc00f78801ef44001fe00f78807b8403f807f900fe03f807f900 (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ paid2019) (woven 330 0x800000000000000000000000000000000000000000000000000000000000000000000000000000 (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ paid2511) (restricted ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ paid5156))))
  exact compare_books correct1135_0 a

end NDCSGeneral.Q3.Fourteen
