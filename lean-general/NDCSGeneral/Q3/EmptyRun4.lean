import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock26 : run schedule fullFee lastBin 16 (segment 53248 2048) cell26 = (623234478926499433984402960754832,cell27) := by decide +kernel

theorem fullBlock27 : run schedule fullFee lastBin 16 (segment 55296 2048) cell27 = (633228470368399745601083219984781,cell28) := by decide +kernel

theorem fullBlock28 : run schedule fullFee lastBin 16 (segment 57344 2048) cell28 = (570753807849271806706600147358008,cell29) := by decide +kernel

theorem fullBlock29 : run schedule fullFee lastBin 16 (segment 59392 2048) cell29 = (500855006173499794121689767726452,cell30) := by decide +kernel

theorem fullBlock30 : run schedule fullFee lastBin 16 (segment 61440 2048) cell30 = (490809451500709382643437574046801,cell31) := by decide +kernel

theorem fullBlock31 : run schedule fullFee lastBin 16 (segment 63488 2048) cell31 = (447264722855012831133316798394014,cell32) := by decide +kernel

end NDCSGeneral.Q3.Twelve
