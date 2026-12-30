import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem pureCredit3 : gather false ⟨3,5,7,7⟩ ⟨110,110,90,90⟩ [6980, 4840, 3360, 1980, 1320, 660, 440, 330, 220, 110]
    (segment 251 80) (segment 7 244).reverse = 1184042491287288356675225611630360683 := by decide +kernel

end NDCSGeneral.Q3.Grid
