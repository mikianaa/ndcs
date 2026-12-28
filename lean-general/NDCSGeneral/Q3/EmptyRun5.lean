import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock32 : run schedule fullFee lastBin 16 (segment 65536 2048) cell32 = (447461609455695340460260569136170,cell33) := by decide +kernel

theorem fullBlock33 : run schedule fullFee lastBin 16 (segment 67584 2048) cell33 = (373377183664480060135473202171325,cell34) := by decide +kernel

theorem fullBlock34 : run schedule fullFee lastBin 16 (segment 69632 2048) cell34 = (379708111176307677454895701630296,cell35) := by decide +kernel

theorem fullBlock35 : run schedule fullFee lastBin 16 (segment 71680 2048) cell35 = (345624760604626692207336267620969,cell36) := by decide +kernel

theorem fullBlock36 : run schedule fullFee lastBin 16 (segment 73728 2048) cell36 = (317137676290453863271540218473037,cell37) := by decide +kernel

theorem fullBlock37 : run schedule fullFee lastBin 16 (segment 75776 2048) cell37 = (296572335420940699442667814997636,cell38) := by decide +kernel

end NDCSGeneral.Q3.Twelve
