import NDCSGeneral.Q3.ScanMany
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def manyBill : Bill := ⟨1132315631953694765873424999889278272,28144521118632638240481377736279701,0⟩

theorem manyCheck : Checked manyQ manyBill := by
  have z0 := manyB0
  have z1 := expand (by decide) z0 manyB1
  have z2 := expand (by decide) z1 manyB2
  have z3 := expand (by decide) z2 manyB3
  have z4 := expand (by decide) z3 manyB4
  have z5 := expand (by decide) z4 manyB5
  have z6 := expand (by decide) z5 manyB6
  have z7 := expand (by decide) z6 manyB7
  have z8 := expand (by decide) z7 manyB8
  have z9 := expand (by decide) z8 manyB9
  have z10 := expand (by decide) z9 manyB10
  have z11 := expand (by decide) z10 manyB11
  have z12 := expand (by decide) z11 manyB12
  have z13 := expand (by decide) z12 manyB13
  have z14 := expand (by decide) z13 manyB14
  have z15 := expand (by decide) z14 manyB15
  have z16 := expand (by decide) z15 manyB16
  have z17 := expand (by decide) z16 manyB17
  have z18 := expand (by decide) z17 manyB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
