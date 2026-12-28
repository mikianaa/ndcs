import NDCSGeneral.Q3.ScanRaw
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def rawBill : Bill := ⟨1248278968985953478209115853982147882,0,0⟩

theorem rawCheck : Checked rawQ rawBill := by
  have z0 := rawB0
  have z1 := expand (by decide) z0 rawB1
  have z2 := expand (by decide) z1 rawB2
  have z3 := expand (by decide) z2 rawB3
  have z4 := expand (by decide) z3 rawB4
  have z5 := expand (by decide) z4 rawB5
  have z6 := expand (by decide) z5 rawB6
  have z7 := expand (by decide) z6 rawB7
  have z8 := expand (by decide) z7 rawB8
  have z9 := expand (by decide) z8 rawB9
  have z10 := expand (by decide) z9 rawB10
  have z11 := expand (by decide) z10 rawB11
  have z12 := expand (by decide) z11 rawB12
  have z13 := expand (by decide) z12 rawB13
  have z14 := expand (by decide) z13 rawB14
  have z15 := expand (by decide) z14 rawB15
  have z16 := expand (by decide) z15 rawB16
  have z17 := expand (by decide) z16 rawB17
  have z18 := expand (by decide) z17 rawB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
