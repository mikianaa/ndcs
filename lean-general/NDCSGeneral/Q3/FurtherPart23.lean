import NDCSGeneral.Q3.FurtherData23

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_184 : walk (span20 638976 2048) from23 = bank184 := by decide +kernel
theorem step20_185 : walk (span20 641024 2048) bank184 = bank185 := by decide +kernel
theorem step20_186 : walk (span20 643072 2048) bank185 = bank186 := by decide +kernel
theorem step20_187 : walk (span20 645120 2048) bank186 = bank187 := by decide +kernel
theorem step20_188 : walk (span20 647168 2048) bank187 = bank188 := by decide +kernel
theorem step20_189 : walk (span20 649216 2048) bank188 = bank189 := by decide +kernel
theorem step20_190 : walk (span20 651264 2048) bank189 = bank190 := by decide +kernel
theorem step20_191 : walk (span20 653312 2048) bank190 = bank191 := by decide +kernel

end NDCSGeneral.Q3.Further
