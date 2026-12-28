import NDCSGeneral.Q3.FurtherData20

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_160 : walk (span20 589824 2048) from20 = bank160 := by decide +kernel
theorem step20_161 : walk (span20 591872 2048) bank160 = bank161 := by decide +kernel
theorem step20_162 : walk (span20 593920 2048) bank161 = bank162 := by decide +kernel
theorem step20_163 : walk (span20 595968 2048) bank162 = bank163 := by decide +kernel
theorem step20_164 : walk (span20 598016 2048) bank163 = bank164 := by decide +kernel
theorem step20_165 : walk (span20 600064 2048) bank164 = bank165 := by decide +kernel
theorem step20_166 : walk (span20 602112 2048) bank165 = bank166 := by decide +kernel
theorem step20_167 : walk (span20 604160 2048) bank166 = bank167 := by decide +kernel

end NDCSGeneral.Q3.Further
