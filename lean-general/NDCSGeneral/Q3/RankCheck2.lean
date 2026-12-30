import NDCSGeneral.Q3.RankCost

namespace NDCSGeneral.Q3.Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ranked2 : auditRank 2 11 [7,11] := by decide +kernel

end NDCSGeneral.Q3.Cells
