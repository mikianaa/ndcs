import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock38 : run schedule fullFee lastBin 16 (segment 77824 2048) cell38 = (263285009980473036393496500824207,cell39) := by decide +kernel

theorem fullBlock39 : run schedule fullFee lastBin 16 (segment 79872 2048) cell39 = (259196674646467207188397580386577,cell40) := by decide +kernel

theorem fullBlock40 : run schedule fullFee lastBin 16 (segment 81920 2048) cell40 = (231407759188750567085119426088860,cell41) := by decide +kernel

theorem fullBlock41 : run schedule fullFee lastBin 16 (segment 83968 2048) cell41 = (210656908413325594038783869304394,cell42) := by decide +kernel

theorem fullBlock42 : run schedule fullFee lastBin 16 (segment 86016 2048) cell42 = (209177066062082292548304812438502,cell43) := by decide +kernel

theorem fullBlock43 : run schedule fullFee lastBin 16 (segment 88064 2048) cell43 = (196981215162400956474289796443117,cell44) := by decide +kernel

end NDCSGeneral.Q3.Twelve
