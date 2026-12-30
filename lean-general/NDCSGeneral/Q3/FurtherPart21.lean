import NDCSGeneral.Q3.FurtherData21

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_168 : walk (span20 606208 2048) from21 = bank168 := by decide +kernel
theorem step20_169 : walk (span20 608256 2048) bank168 = bank169 := by decide +kernel
theorem step20_170 : walk (span20 610304 2048) bank169 = bank170 := by decide +kernel
theorem step20_171 : walk (span20 612352 2048) bank170 = bank171 := by decide +kernel
theorem step20_172 : walk (span20 614400 2048) bank171 = bank172 := by decide +kernel
theorem step20_173 : walk (span20 616448 2048) bank172 = bank173 := by decide +kernel
theorem step20_174 : walk (span20 618496 2048) bank173 = bank174 := by decide +kernel
theorem step20_175 : walk (span20 620544 2048) bank174 = bank175 := by decide +kernel

end NDCSGeneral.Q3.Further
