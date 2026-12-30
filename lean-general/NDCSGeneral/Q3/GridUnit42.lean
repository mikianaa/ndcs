import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem unit4_2 : gather true ⟨6,6,2,6⟩ ⟨90,90,146,109⟩ [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146]
    (segment 179 72) (segment 7 172).reverse = 4992212047815851896025071703521815460 := by decide +kernel


end NDCSGeneral.Q3.Grid
