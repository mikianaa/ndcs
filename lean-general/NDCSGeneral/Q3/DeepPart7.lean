import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem deepBlock56 : scan (segment 114688 2048) meter56 = meter57 := by decide +kernel
theorem deepBlock57 : scan (segment 116736 2048) meter57 = meter58 := by decide +kernel
theorem deepBlock58 : scan (segment 118784 2048) meter58 = meter59 := by decide +kernel
theorem deepBlock59 : scan (segment 120832 2048) meter59 = meter60 := by decide +kernel
theorem deepBlock60 : scan (segment 122880 2048) meter60 = meter61 := by decide +kernel
theorem deepBlock61 : scan (segment 124928 2048) meter61 = meter62 := by decide +kernel
theorem deepBlock62 : scan (segment 126976 2048) meter62 = meter63 := by decide +kernel
theorem deepBlock63 : scan (segment 129024 2048) meter63 = meter64 := by decide +kernel

end NDCSGeneral.Q3.Blocked
