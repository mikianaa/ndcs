import NDCSGeneral.Q3.ScanShy
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def shyBill : Bill := ⟨670502717281436772017067711275225752,11500398544527720721974841865289765,0⟩

theorem shyCheck : Checked shyQ shyBill := by
  have z0 := shyB0
  have z1 := expand (by decide) z0 shyB1
  have z2 := expand (by decide) z1 shyB2
  have z3 := expand (by decide) z2 shyB3
  have z4 := expand (by decide) z3 shyB4
  have z5 := expand (by decide) z4 shyB5
  have z6 := expand (by decide) z5 shyB6
  have z7 := expand (by decide) z6 shyB7
  have z8 := expand (by decide) z7 shyB8
  have z9 := expand (by decide) z8 shyB9
  have z10 := expand (by decide) z9 shyB10
  have z11 := expand (by decide) z10 shyB11
  have z12 := expand (by decide) z11 shyB12
  have z13 := expand (by decide) z12 shyB13
  have z14 := expand (by decide) z13 shyB14
  have z15 := expand (by decide) z14 shyB15
  have z16 := expand (by decide) z15 shyB16
  have z17 := expand (by decide) z16 shyB17
  have z18 := expand (by decide) z17 shyB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
