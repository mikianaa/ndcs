import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock62 : run schedule fullFee lastBin 16 (segment 126976 2048) cell62 = (113536801979269392989619409866267,cell63) := by decide +kernel

theorem fullBlock63 : run schedule fullFee lastBin 16 (segment 129024 2048) cell63 = (105539355902964311792727488529078,cell64) := by decide +kernel

theorem fullBlock64 : run schedule fullFee lastBin 16 (segment 131072 2048) cell64 = (102989653586674672970757070703647,cell65) := by decide +kernel

theorem fullBlock65 : run schedule fullFee lastBin 16 (segment 133120 2048) cell65 = (93739840511550008459989503479234,cell66) := by decide +kernel

theorem fullBlock66 : run schedule fullFee lastBin 16 (segment 135168 2048) cell66 = (103586748766897860493841371671105,cell67) := by decide +kernel

theorem fullBlock67 : run schedule fullFee lastBin 16 (segment 137216 2048) cell67 = (87079606841533016652286854060969,cell68) := by decide +kernel

end NDCSGeneral.Q3.Twelve
