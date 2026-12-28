import NDCSGeneral.Q3.FurtherData28

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_224 : walk (span20 720896 2048) from28 = bank224 := by decide +kernel
theorem step20_225 : walk (span20 722944 2048) bank224 = bank225 := by decide +kernel
theorem step20_226 : walk (span20 724992 2048) bank225 = bank226 := by decide +kernel
theorem step20_227 : walk (span20 727040 2048) bank226 = bank227 := by decide +kernel
theorem step20_228 : walk (span20 729088 2048) bank227 = bank228 := by decide +kernel
theorem step20_229 : walk (span20 731136 2048) bank228 = bank229 := by decide +kernel
theorem step20_230 : walk (span20 733184 2048) bank229 = bank230 := by decide +kernel
theorem step20_231 : walk (span20 735232 2048) bank230 = bank231 := by decide +kernel

end NDCSGeneral.Q3.Further
