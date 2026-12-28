import NDCSGeneral.Q3.ScanSeven
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def sevenBill : Bill := ⟨458277085477391068721775187631004656,0,0⟩

theorem sevenCheck : Checked sevenQ sevenBill := by
  have z0 := sevenB0
  have z1 := expand (by decide) z0 sevenB1
  have z2 := expand (by decide) z1 sevenB2
  have z3 := expand (by decide) z2 sevenB3
  have z4 := expand (by decide) z3 sevenB4
  have z5 := expand (by decide) z4 sevenB5
  have z6 := expand (by decide) z5 sevenB6
  have z7 := expand (by decide) z6 sevenB7
  have z8 := expand (by decide) z7 sevenB8
  have z9 := expand (by decide) z8 sevenB9
  have z10 := expand (by decide) z9 sevenB10
  have z11 := expand (by decide) z10 sevenB11
  have z12 := expand (by decide) z11 sevenB12
  have z13 := expand (by decide) z12 sevenB13
  have z14 := expand (by decide) z13 sevenB14
  have z15 := expand (by decide) z14 sevenB15
  have z16 := expand (by decide) z15 sevenB16
  have z17 := expand (by decide) z16 sevenB17
  have z18 := expand (by decide) z17 sevenB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
