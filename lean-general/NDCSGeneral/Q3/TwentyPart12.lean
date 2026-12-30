import NDCSGeneral.Q3.TwentyData

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem knotBlock96 : scan (segment 196608 2048) meter96 = meter97 := by decide +kernel
theorem knotBlock97 : scan (segment 198656 2048) meter97 = meter98 := by decide +kernel
theorem knotBlock98 : scan (segment 200704 2048) meter98 = meter99 := by decide +kernel
theorem knotBlock99 : scan (segment 202752 2048) meter99 = meter100 := by decide +kernel
theorem knotBlock100 : scan (segment 204800 2048) meter100 = meter101 := by decide +kernel
theorem knotBlock101 : scan (segment 206848 2048) meter101 = meter102 := by decide +kernel
theorem knotBlock102 : scan (segment 208896 2048) meter102 = meter103 := by decide +kernel
theorem knotBlock103 : scan (segment 210944 2048) meter103 = meter104 := by decide +kernel

end NDCSGeneral.Q3.Twenty
