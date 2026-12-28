import NDCSGeneral.Q3.LongData

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem longBlock80 : scan (segment 163840 2048) meter80 = meter81 := by decide +kernel
theorem longBlock81 : scan (segment 165888 2048) meter81 = meter82 := by decide +kernel
theorem longBlock82 : scan (segment 167936 2048) meter82 = meter83 := by decide +kernel
theorem longBlock83 : scan (segment 169984 2048) meter83 = meter84 := by decide +kernel
theorem longBlock84 : scan (segment 172032 2048) meter84 = meter85 := by decide +kernel
theorem longBlock85 : scan (segment 174080 2048) meter85 = meter86 := by decide +kernel
theorem longBlock86 : scan (segment 176128 2048) meter86 = meter87 := by decide +kernel
theorem longBlock87 : scan (segment 178176 2048) meter87 = meter88 := by decide +kernel

end NDCSGeneral.Q3.Wide
