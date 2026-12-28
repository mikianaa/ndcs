import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock44 : run schedule fullFee lastBin 16 (segment 90112 2048) cell44 = (184759022191711323096800505628126,cell45) := by decide +kernel

theorem fullBlock45 : run schedule fullFee lastBin 16 (segment 92160 2048) cell45 = (196911558142161786307593814649368,cell46) := by decide +kernel

theorem fullBlock46 : run schedule fullFee lastBin 16 (segment 94208 2048) cell46 = (187695829557332023091000962810973,cell47) := by decide +kernel

theorem fullBlock47 : run schedule fullFee lastBin 16 (segment 96256 2048) cell47 = (166911084544384914384668746248871,cell48) := by decide +kernel

theorem fullBlock48 : run schedule fullFee lastBin 16 (segment 98304 2048) cell48 = (173079303627154326064813130712394,cell49) := by decide +kernel

theorem fullBlock49 : run schedule fullFee lastBin 16 (segment 100352 2048) cell49 = (175843350340675840162532148927587,cell50) := by decide +kernel

end NDCSGeneral.Q3.Twelve
