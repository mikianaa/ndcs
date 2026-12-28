import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock80 : run schedule fullFee lastBin 16 (segment 163840 2048) cell80 = (54432246755635940161975047201648,cell81) := by decide +kernel

theorem fullBlock81 : run schedule fullFee lastBin 16 (segment 165888 2048) cell81 = (51852795799927060410651887471477,cell82) := by decide +kernel

theorem fullBlock82 : run schedule fullFee lastBin 16 (segment 167936 2048) cell82 = (47851127012859074573860049194054,cell83) := by decide +kernel

theorem fullBlock83 : run schedule fullFee lastBin 16 (segment 169984 2048) cell83 = (49833231990323950922346731237246,cell84) := by decide +kernel

theorem fullBlock84 : run schedule fullFee lastBin 16 (segment 172032 2048) cell84 = (47832146020668868704902538957518,cell85) := by decide +kernel

theorem fullBlock85 : run schedule fullFee lastBin 16 (segment 174080 2048) cell85 = (43653732146568067828516458581790,cell86) := by decide +kernel

end NDCSGeneral.Q3.Twelve
