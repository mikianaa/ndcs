import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock50 : run schedule fullFee lastBin 16 (segment 102400 2048) cell50 = (151866227479700367948872344677963,cell51) := by decide +kernel

theorem fullBlock51 : run schedule fullFee lastBin 16 (segment 104448 2048) cell51 = (160143942357049722782815605214146,cell52) := by decide +kernel

theorem fullBlock52 : run schedule fullFee lastBin 16 (segment 106496 2048) cell52 = (149595196740566499254550230042895,cell53) := by decide +kernel

theorem fullBlock53 : run schedule fullFee lastBin 16 (segment 108544 2048) cell53 = (147078531879973482441916324711496,cell54) := by decide +kernel

theorem fullBlock54 : run schedule fullFee lastBin 16 (segment 110592 2048) cell54 = (142820243167238965077632705271687,cell55) := by decide +kernel

theorem fullBlock55 : run schedule fullFee lastBin 16 (segment 112640 2048) cell55 = (136287126340107823143520446365148,cell56) := by decide +kernel

end NDCSGeneral.Q3.Twelve
