import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock116 : run schedule fullFee lastBin 16 (segment 237568 2048) cell116 = (29674114142851331949441672982138,cell117) := by decide +kernel

theorem fullBlock117 : run schedule fullFee lastBin 16 (segment 239616 2048) cell117 = (29027712232237250299564897547431,cell118) := by decide +kernel

theorem fullBlock118 : run schedule fullFee lastBin 16 (segment 241664 2048) cell118 = (28573729725105207290547133285510,cell119) := by decide +kernel

theorem fullBlock119 : run schedule fullFee lastBin 16 (segment 243712 2048) cell119 = (28106329976343338091198846342808,cell120) := by decide +kernel

theorem fullBlock120 : run schedule fullFee lastBin 16 (segment 245760 2048) cell120 = (26994059745794535516730527328849,cell121) := by decide +kernel

theorem fullBlock121 : run schedule fullFee lastBin 16 (segment 247808 2048) cell121 = (27862430239388330552647275337637,cell122) := by decide +kernel

end NDCSGeneral.Q3.Twelve
