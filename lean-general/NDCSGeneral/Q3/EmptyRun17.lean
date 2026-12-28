import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock104 : run schedule fullFee lastBin 16 (segment 212992 2048) cell104 = (35393450854163135684036807643041,cell105) := by decide +kernel

theorem fullBlock105 : run schedule fullFee lastBin 16 (segment 215040 2048) cell105 = (32585756845183520810936634012908,cell106) := by decide +kernel

theorem fullBlock106 : run schedule fullFee lastBin 16 (segment 217088 2048) cell106 = (34967986131033736305530833475898,cell107) := by decide +kernel

theorem fullBlock107 : run schedule fullFee lastBin 16 (segment 219136 2048) cell107 = (33866833866627736997241095343699,cell108) := by decide +kernel

theorem fullBlock108 : run schedule fullFee lastBin 16 (segment 221184 2048) cell108 = (33173999259875500313100956572414,cell109) := by decide +kernel

theorem fullBlock109 : run schedule fullFee lastBin 16 (segment 223232 2048) cell109 = (32683617554383092911350850119082,cell110) := by decide +kernel

end NDCSGeneral.Q3.Twelve
