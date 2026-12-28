import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem unit5_1 : gather true ⟨6,6,6,2⟩ ⟨90,90,109,146⟩ [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146]
    (segment 97 82) (segment 7 90).reverse = 15760260944273627551359200349422261729 := by decide +kernel

end NDCSGeneral.Q3.Grid
