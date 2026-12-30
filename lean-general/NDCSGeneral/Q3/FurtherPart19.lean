import NDCSGeneral.Q3.FurtherData19

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_152 : walk (span20 573440 2048) from19 = bank152 := by decide +kernel
theorem step20_153 : walk (span20 575488 2048) bank152 = bank153 := by decide +kernel
theorem step20_154 : walk (span20 577536 2048) bank153 = bank154 := by decide +kernel
theorem step20_155 : walk (span20 579584 2048) bank154 = bank155 := by decide +kernel
theorem step20_156 : walk (span20 581632 2048) bank155 = bank156 := by decide +kernel
theorem step20_157 : walk (span20 583680 2048) bank156 = bank157 := by decide +kernel
theorem step20_158 : walk (span20 585728 2048) bank157 = bank158 := by decide +kernel
theorem step20_159 : walk (span20 587776 2048) bank158 = bank159 := by decide +kernel

end NDCSGeneral.Q3.Further
