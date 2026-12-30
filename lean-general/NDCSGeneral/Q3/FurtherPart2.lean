import NDCSGeneral.Q3.FurtherData2

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_16 : walk (span20 294912 2048) from2 = bank16 := by decide +kernel
theorem step20_17 : walk (span20 296960 2048) bank16 = bank17 := by decide +kernel
theorem step20_18 : walk (span20 299008 2048) bank17 = bank18 := by decide +kernel
theorem step20_19 : walk (span20 301056 2048) bank18 = bank19 := by decide +kernel
theorem step20_20 : walk (span20 303104 2048) bank19 = bank20 := by decide +kernel
theorem step20_21 : walk (span20 305152 2048) bank20 = bank21 := by decide +kernel
theorem step20_22 : walk (span20 307200 2048) bank21 = bank22 := by decide +kernel
theorem step20_23 : walk (span20 309248 2048) bank22 = bank23 := by decide +kernel

end NDCSGeneral.Q3.Further
