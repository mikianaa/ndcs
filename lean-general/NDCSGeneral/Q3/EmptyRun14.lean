import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock86 : run schedule fullFee lastBin 16 (segment 176128 2048) cell86 = (45813455789924899276798261708805,cell87) := by decide +kernel

theorem fullBlock87 : run schedule fullFee lastBin 16 (segment 178176 2048) cell87 = (48929358067895253881742713156776,cell88) := by decide +kernel

theorem fullBlock88 : run schedule fullFee lastBin 16 (segment 180224 2048) cell88 = (42506992144506545738151024912172,cell89) := by decide +kernel

theorem fullBlock89 : run schedule fullFee lastBin 16 (segment 182272 2048) cell89 = (44291279989247938871254011080706,cell90) := by decide +kernel

theorem fullBlock90 : run schedule fullFee lastBin 16 (segment 184320 2048) cell90 = (45745632623715427653568005651482,cell91) := by decide +kernel

theorem fullBlock91 : run schedule fullFee lastBin 16 (segment 186368 2048) cell91 = (41126254411491757354637777079397,cell92) := by decide +kernel

end NDCSGeneral.Q3.Twelve
