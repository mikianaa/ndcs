import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock74 : run schedule fullFee lastBin 16 (segment 151552 2048) cell74 = (71898973173696856710151821250140,cell75) := by decide +kernel

theorem fullBlock75 : run schedule fullFee lastBin 16 (segment 153600 2048) cell75 = (65833956109850692046649281947158,cell76) := by decide +kernel

theorem fullBlock76 : run schedule fullFee lastBin 16 (segment 155648 2048) cell76 = (64268790366483393117820624331179,cell77) := by decide +kernel

theorem fullBlock77 : run schedule fullFee lastBin 16 (segment 157696 2048) cell77 = (60073417544032601014357670103428,cell78) := by decide +kernel

theorem fullBlock78 : run schedule fullFee lastBin 16 (segment 159744 2048) cell78 = (60666971230240745934227167732642,cell79) := by decide +kernel

theorem fullBlock79 : run schedule fullFee lastBin 16 (segment 161792 2048) cell79 = (55288963568191198742101477065365,cell80) := by decide +kernel

end NDCSGeneral.Q3.Twelve
