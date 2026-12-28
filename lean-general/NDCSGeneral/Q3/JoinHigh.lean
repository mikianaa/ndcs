import NDCSGeneral.Q3.ScanHigh
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def highBill : Bill := ⟨673642266338621592149297535096327045,0,0⟩

theorem highCheck : Checked highQ highBill := by
  have z0 := highB0
  have z1 := expand (by decide) z0 highB1
  have z2 := expand (by decide) z1 highB2
  have z3 := expand (by decide) z2 highB3
  have z4 := expand (by decide) z3 highB4
  have z5 := expand (by decide) z4 highB5
  have z6 := expand (by decide) z5 highB6
  have z7 := expand (by decide) z6 highB7
  have z8 := expand (by decide) z7 highB8
  have z9 := expand (by decide) z8 highB9
  have z10 := expand (by decide) z9 highB10
  have z11 := expand (by decide) z10 highB11
  have z12 := expand (by decide) z11 highB12
  have z13 := expand (by decide) z12 highB13
  have z14 := expand (by decide) z13 highB14
  have z15 := expand (by decide) z14 highB15
  have z16 := expand (by decide) z15 highB16
  have z17 := expand (by decide) z16 highB17
  have z18 := expand (by decide) z17 highB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
