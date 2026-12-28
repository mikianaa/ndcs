import NDCSGeneral.Q3.FurtherData5

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
set_option maxRecDepth 40000
set_option maxHeartbeats 96000000

theorem step20_40 : walk (span20 344064 2048) from5 = bank40 := by decide +kernel
theorem step20_41 : walk (span20 346112 2048) bank40 = bank41 := by decide +kernel
theorem step20_42 : walk (span20 348160 2048) bank41 = bank42 := by decide +kernel
theorem step20_43 : walk (span20 350208 2048) bank42 = bank43 := by decide +kernel
theorem step20_44 : walk (span20 352256 2048) bank43 = bank44 := by decide +kernel
theorem step20_45 : walk (span20 354304 2048) bank44 = bank45 := by decide +kernel
theorem step20_46 : walk (span20 356352 2048) bank45 = bank46 := by decide +kernel
theorem step20_47 : walk (span20 358400 2048) bank46 = bank47 := by decide +kernel

end NDCSGeneral.Q3.Further
