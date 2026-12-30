import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock110 : run schedule fullFee lastBin 16 (segment 225280 2048) cell110 = (31427769106522681252735326814742,cell111) := by decide +kernel

theorem fullBlock111 : run schedule fullFee lastBin 16 (segment 227328 2048) cell111 = (32844800239590247224241659514095,cell112) := by decide +kernel

theorem fullBlock112 : run schedule fullFee lastBin 16 (segment 229376 2048) cell112 = (32374851465105846014027442385783,cell113) := by decide +kernel

theorem fullBlock113 : run schedule fullFee lastBin 16 (segment 231424 2048) cell113 = (28923473414896463432740754374834,cell114) := by decide +kernel

theorem fullBlock114 : run schedule fullFee lastBin 16 (segment 233472 2048) cell114 = (29185788853824198568745452061734,cell115) := by decide +kernel

theorem fullBlock115 : run schedule fullFee lastBin 16 (segment 235520 2048) cell115 = (27123552355791443332214349064219,cell116) := by decide +kernel

end NDCSGeneral.Q3.Twelve
