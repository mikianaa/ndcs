import NDCSGeneral.Q3.RankCost

namespace NDCSGeneral.Q3.Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem ranked4 : auditRank 4 17 [7,11,13,17] := by decide +kernel

end NDCSGeneral.Q3.Cells
