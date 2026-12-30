import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock92 : run schedule fullFee lastBin 16 (segment 188416 2048) cell92 = (41825353368530442871764381145539,cell93) := by decide +kernel

theorem fullBlock93 : run schedule fullFee lastBin 16 (segment 190464 2048) cell93 = (41502663262797198170569210374362,cell94) := by decide +kernel

theorem fullBlock94 : run schedule fullFee lastBin 16 (segment 192512 2048) cell94 = (40483196739052788160564365271234,cell95) := by decide +kernel

theorem fullBlock95 : run schedule fullFee lastBin 16 (segment 194560 2048) cell95 = (40156015135651860292102035916560,cell96) := by decide +kernel

theorem fullBlock96 : run schedule fullFee lastBin 16 (segment 196608 2048) cell96 = (40778444832445128473406494715513,cell97) := by decide +kernel

theorem fullBlock97 : run schedule fullFee lastBin 16 (segment 198656 2048) cell97 = (37437989102799452320052031008244,cell98) := by decide +kernel

end NDCSGeneral.Q3.Twelve
