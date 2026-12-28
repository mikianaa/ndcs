import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock56 : run schedule fullFee lastBin 16 (segment 114688 2048) cell56 = (134550107572150184445880496814012,cell57) := by decide +kernel

theorem fullBlock57 : run schedule fullFee lastBin 16 (segment 116736 2048) cell57 = (130521720504332729748274582705970,cell58) := by decide +kernel

theorem fullBlock58 : run schedule fullFee lastBin 16 (segment 118784 2048) cell58 = (126461407492497805919456276392033,cell59) := by decide +kernel

theorem fullBlock59 : run schedule fullFee lastBin 16 (segment 120832 2048) cell59 = (128248635143575959947650327701133,cell60) := by decide +kernel

theorem fullBlock60 : run schedule fullFee lastBin 16 (segment 122880 2048) cell60 = (118704554294790468159470289910272,cell61) := by decide +kernel

theorem fullBlock61 : run schedule fullFee lastBin 16 (segment 124928 2048) cell61 = (112283306720414050309790912661157,cell62) := by decide +kernel

end NDCSGeneral.Q3.Twelve
