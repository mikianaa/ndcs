import NDCSGeneral.Q3.TwentyData

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem knotBlock56 : scan (segment 114688 2048) meter56 = meter57 := by decide +kernel
theorem knotBlock57 : scan (segment 116736 2048) meter57 = meter58 := by decide +kernel
theorem knotBlock58 : scan (segment 118784 2048) meter58 = meter59 := by decide +kernel
theorem knotBlock59 : scan (segment 120832 2048) meter59 = meter60 := by decide +kernel
theorem knotBlock60 : scan (segment 122880 2048) meter60 = meter61 := by decide +kernel
theorem knotBlock61 : scan (segment 124928 2048) meter61 = meter62 := by decide +kernel
theorem knotBlock62 : scan (segment 126976 2048) meter62 = meter63 := by decide +kernel
theorem knotBlock63 : scan (segment 129024 2048) meter63 = meter64 := by decide +kernel

end NDCSGeneral.Q3.Twenty
