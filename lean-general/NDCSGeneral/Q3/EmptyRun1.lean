import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock8 : run schedule fullFee lastBin 16 (segment 16384 2048) cell8 = (6230475167229397842729598456167822,cell9) := by decide +kernel

theorem fullBlock9 : run schedule fullFee lastBin 16 (segment 18432 2048) cell9 = (4552791951488014667909370524444270,cell10) := by decide +kernel

theorem fullBlock10 : run schedule fullFee lastBin 16 (segment 20480 2048) cell10 = (3598530351822665738089679954605715,cell11) := by decide +kernel

theorem fullBlock11 : run schedule fullFee lastBin 16 (segment 22528 2048) cell11 = (3233028441784568919498492108848531,cell12) := by decide +kernel

theorem fullBlock12 : run schedule fullFee lastBin 16 (segment 24576 2048) cell12 = (2699230190126400107259471185595441,cell13) := by decide +kernel

theorem fullBlock13 : run schedule fullFee lastBin 16 (segment 26624 2048) cell13 = (2585294860077620803172432409744481,cell14) := by decide +kernel

end NDCSGeneral.Q3.Twelve
