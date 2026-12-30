import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem pureCredit5 : gather false ⟨3,5,7,7⟩ ⟨110,110,90,90⟩ [6980, 4840, 3360, 1980, 1320, 660, 440, 330, 220, 110]
    (segment 409 78) (segment 7 402).reverse = 664087057644416078760614031795106029 := by decide +kernel

end NDCSGeneral.Q3.Grid
