import NDCSGeneral.Q3.ScanTriangle
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def triangleBill : Bill := ⟨283249205709334901272478110837299195,68542286706349206349206349206349206,0⟩

theorem triangleCheck : Checked triangleQ triangleBill := by
  have z0 := triangleB0
  have z1 := expand (by decide) z0 triangleB1
  have z2 := expand (by decide) z1 triangleB2
  have z3 := expand (by decide) z2 triangleB3
  have z4 := expand (by decide) z3 triangleB4
  have z5 := expand (by decide) z4 triangleB5
  have z6 := expand (by decide) z5 triangleB6
  have z7 := expand (by decide) z6 triangleB7
  have z8 := expand (by decide) z7 triangleB8
  have z9 := expand (by decide) z8 triangleB9
  have z10 := expand (by decide) z9 triangleB10
  have z11 := expand (by decide) z10 triangleB11
  have z12 := expand (by decide) z11 triangleB12
  have z13 := expand (by decide) z12 triangleB13
  have z14 := expand (by decide) z13 triangleB14
  have z15 := expand (by decide) z14 triangleB15
  have z16 := expand (by decide) z15 triangleB16
  have z17 := expand (by decide) z16 triangleB17
  have z18 := expand (by decide) z17 triangleB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
