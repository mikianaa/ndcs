import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock98 : run schedule fullFee lastBin 16 (segment 200704 2048) cell98 = (38286947601213213856708036964568,cell99) := by decide +kernel

theorem fullBlock99 : run schedule fullFee lastBin 16 (segment 202752 2048) cell99 = (36622352906845179808196004196857,cell100) := by decide +kernel

theorem fullBlock100 : run schedule fullFee lastBin 16 (segment 204800 2048) cell100 = (37450354619266068001758742753220,cell101) := by decide +kernel

theorem fullBlock101 : run schedule fullFee lastBin 16 (segment 206848 2048) cell101 = (38472784161354525381064717451554,cell102) := by decide +kernel

theorem fullBlock102 : run schedule fullFee lastBin 16 (segment 208896 2048) cell102 = (38807167193425332924764312279246,cell103) := by decide +kernel

theorem fullBlock103 : run schedule fullFee lastBin 16 (segment 210944 2048) cell103 = (33352605261152758353816896598648,cell104) := by decide +kernel

end NDCSGeneral.Q3.Twelve
