import NDCSGeneral.Q3.EmptyFee

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem fullBlock14 : run schedule fullFee lastBin 16 (segment 28672 2048) cell14 = (2126805858646499730427856220583603,cell15) := by decide +kernel

theorem fullBlock15 : run schedule fullFee lastBin 16 (segment 30720 2048) cell15 = (1956590584721992958189660277713805,cell16) := by decide +kernel

theorem fullBlock16 : run schedule fullFee lastBin 16 (segment 32768 2048) cell16 = (1768734608369675272994614778786833,cell17) := by decide +kernel

theorem fullBlock17 : run schedule fullFee lastBin 16 (segment 34816 2048) cell17 = (1432428320525372162021971663762140,cell18) := by decide +kernel

theorem fullBlock18 : run schedule fullFee lastBin 16 (segment 36864 2048) cell18 = (1233201956240415985842175104861293,cell19) := by decide +kernel

theorem fullBlock19 : run schedule fullFee lastBin 16 (segment 38912 2048) cell19 = (1079579212057503654702231839682094,cell20) := by decide +kernel

end NDCSGeneral.Q3.Twelve
