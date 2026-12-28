import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock68 : run schedule fullFee lastBin 16 (segment 139264 2048) cell68 = (93930394315786326679048302202813,cell69) := by decide +kernel

theorem fullBlock69 : run schedule fullFee lastBin 16 (segment 141312 2048) cell69 = (80513701578476611002188343912309,cell70) := by decide +kernel

theorem fullBlock70 : run schedule fullFee lastBin 16 (segment 143360 2048) cell70 = (76757544582071122619746636775589,cell71) := by decide +kernel

theorem fullBlock71 : run schedule fullFee lastBin 16 (segment 145408 2048) cell71 = (80794795623467394400958709272159,cell72) := by decide +kernel

theorem fullBlock72 : run schedule fullFee lastBin 16 (segment 147456 2048) cell72 = (76371355879990359624480635248662,cell73) := by decide +kernel

theorem fullBlock73 : run schedule fullFee lastBin 16 (segment 149504 2048) cell73 = (73498474538652445467121272425306,cell74) := by decide +kernel

end NDCSGeneral.Q3.Twelve
