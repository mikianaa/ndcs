import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock20 : run schedule fullFee lastBin 16 (segment 40960 2048) cell20 = (1013923985512832550450815833865245,cell21) := by decide +kernel

theorem fullBlock21 : run schedule fullFee lastBin 16 (segment 43008 2048) cell21 = (807432549827371172271721382406591,cell22) := by decide +kernel

theorem fullBlock22 : run schedule fullFee lastBin 16 (segment 45056 2048) cell22 = (755077273145822045821257010975231,cell23) := by decide +kernel

theorem fullBlock23 : run schedule fullFee lastBin 16 (segment 47104 2048) cell23 = (768446580595695605654172053749548,cell24) := by decide +kernel

theorem fullBlock24 : run schedule fullFee lastBin 16 (segment 49152 2048) cell24 = (710987259734158183748276195216994,cell25) := by decide +kernel

theorem fullBlock25 : run schedule fullFee lastBin 16 (segment 51200 2048) cell25 = (691251610480005368375933146812574,cell26) := by decide +kernel

end NDCSGeneral.Q3.Twelve
