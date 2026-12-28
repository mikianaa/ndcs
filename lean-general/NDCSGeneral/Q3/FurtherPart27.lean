import NDCSGeneral.Q3.FurtherData27

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_216 : walk (span20 704512 2048) from27 = bank216 := by decide +kernel
theorem step20_217 : walk (span20 706560 2048) bank216 = bank217 := by decide +kernel
theorem step20_218 : walk (span20 708608 2048) bank217 = bank218 := by decide +kernel
theorem step20_219 : walk (span20 710656 2048) bank218 = bank219 := by decide +kernel
theorem step20_220 : walk (span20 712704 2048) bank219 = bank220 := by decide +kernel
theorem step20_221 : walk (span20 714752 2048) bank220 = bank221 := by decide +kernel
theorem step20_222 : walk (span20 716800 2048) bank221 = bank222 := by decide +kernel
theorem step20_223 : walk (span20 718848 2048) bank222 = bank223 := by decide +kernel

end NDCSGeneral.Q3.Further
