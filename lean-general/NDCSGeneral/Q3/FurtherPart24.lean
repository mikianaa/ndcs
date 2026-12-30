import NDCSGeneral.Q3.FurtherData24

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_192 : walk (span20 655360 2048) from24 = bank192 := by decide +kernel
theorem step20_193 : walk (span20 657408 2048) bank192 = bank193 := by decide +kernel
theorem step20_194 : walk (span20 659456 2048) bank193 = bank194 := by decide +kernel
theorem step20_195 : walk (span20 661504 2048) bank194 = bank195 := by decide +kernel
theorem step20_196 : walk (span20 663552 2048) bank195 = bank196 := by decide +kernel
theorem step20_197 : walk (span20 665600 2048) bank196 = bank197 := by decide +kernel
theorem step20_198 : walk (span20 667648 2048) bank197 = bank198 := by decide +kernel
theorem step20_199 : walk (span20 669696 2048) bank198 = bank199 := by decide +kernel

end NDCSGeneral.Q3.Further
