import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock122 : run schedule fullFee lastBin 16 (segment 249856 2048) cell122 = (26265482133482485149320368756323,cell123) := by decide +kernel

theorem fullBlock123 : run schedule fullFee lastBin 16 (segment 251904 2048) cell123 = (25354717723501567767961884827257,cell124) := by decide +kernel

theorem fullBlock124 : run schedule fullFee lastBin 16 (segment 253952 2048) cell124 = (25693816729830521583758054554452,cell125) := by decide +kernel

theorem fullBlock125 : run schedule fullFee lastBin 16 (segment 256000 2048) cell125 = (23142163640446948406555838962312,cell126) := by decide +kernel

theorem fullBlock126 : run schedule fullFee lastBin 16 (segment 258048 2048) cell126 = (24827614706713565783797848968796,cell127) := by decide +kernel

theorem fullBlock127 : run schedule fullFee lastBin 16 (segment 260096 2048) cell127 = (22627775974587328568756299984485,cell128) := by decide +kernel

end NDCSGeneral.Q3.Twelve
