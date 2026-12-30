import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem unit5_0 : gather true ⟨6,6,6,2⟩ ⟨90,90,109,146⟩ [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146]
    (segment 7 90) (segment 7 0).reverse = 107217179386419610945947046889797146871 := by decide +kernel

end NDCSGeneral.Q3.Grid
