import NDCSGeneral.Q3.FurtherData26

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_208 : walk (span20 688128 2048) from26 = bank208 := by decide +kernel
theorem step20_209 : walk (span20 690176 2048) bank208 = bank209 := by decide +kernel
theorem step20_210 : walk (span20 692224 2048) bank209 = bank210 := by decide +kernel
theorem step20_211 : walk (span20 694272 2048) bank210 = bank211 := by decide +kernel
theorem step20_212 : walk (span20 696320 2048) bank211 = bank212 := by decide +kernel
theorem step20_213 : walk (span20 698368 2048) bank212 = bank213 := by decide +kernel
theorem step20_214 : walk (span20 700416 2048) bank213 = bank214 := by decide +kernel
theorem step20_215 : walk (span20 702464 2048) bank214 = bank215 := by decide +kernel

end NDCSGeneral.Q3.Further
