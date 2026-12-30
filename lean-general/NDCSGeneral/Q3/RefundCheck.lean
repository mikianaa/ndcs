import NDCSGeneral.Q3.Refund

namespace NDCSGeneral.Q3.Three
open DP Sieve

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem refund_check : collect (segment 7 502) [] =
    95145688135750958012906907644620026000 := by decide +kernel

end NDCSGeneral.Q3.Three
