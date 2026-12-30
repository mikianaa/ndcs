import NDCSGeneral.Q3.ScanLarge
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def largeBill : Bill := ⟨390779562172019192840951609417605625,81070188492063492063492063492063492,0⟩

theorem largeCheck : Checked largeQ largeBill := by
  have z0 := largeB0
  have z1 := expand (by decide) z0 largeB1
  have z2 := expand (by decide) z1 largeB2
  have z3 := expand (by decide) z2 largeB3
  have z4 := expand (by decide) z3 largeB4
  have z5 := expand (by decide) z4 largeB5
  have z6 := expand (by decide) z5 largeB6
  have z7 := expand (by decide) z6 largeB7
  have z8 := expand (by decide) z7 largeB8
  have z9 := expand (by decide) z8 largeB9
  have z10 := expand (by decide) z9 largeB10
  have z11 := expand (by decide) z10 largeB11
  have z12 := expand (by decide) z11 largeB12
  have z13 := expand (by decide) z12 largeB13
  have z14 := expand (by decide) z13 largeB14
  have z15 := expand (by decide) z14 largeB15
  have z16 := expand (by decide) z15 largeB16
  have z17 := expand (by decide) z16 largeB17
  have z18 := expand (by decide) z17 largeB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
