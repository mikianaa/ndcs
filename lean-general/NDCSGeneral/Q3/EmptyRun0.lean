import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock2 : run schedule fullFee lastBin 16 (segment 4096 2048) cell2 = (61585981090843496816436952850696694,cell3) := by decide +kernel

theorem fullBlock3 : run schedule fullFee lastBin 16 (segment 6144 2048) cell3 = (34503386574138236393527425863371124,cell4) := by decide +kernel

theorem fullBlock4 : run schedule fullFee lastBin 16 (segment 8192 2048) cell4 = (21018408016881673897471076296124826,cell5) := by decide +kernel

theorem fullBlock5 : run schedule fullFee lastBin 16 (segment 10240 2048) cell5 = (12887865159860014712580738233470603,cell6) := by decide +kernel

theorem fullBlock6 : run schedule fullFee lastBin 16 (segment 12288 2048) cell6 = (10290435934534075058398970572961893,cell7) := by decide +kernel

theorem fullBlock7 : run schedule fullFee lastBin 16 (segment 14336 2048) cell7 = (8481543046141666933878295961149646,cell8) := by decide +kernel

end NDCSGeneral.Q3.Twelve
