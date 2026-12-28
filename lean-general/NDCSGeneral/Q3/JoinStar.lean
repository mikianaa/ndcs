import NDCSGeneral.Q3.ScanStar
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def starBill : Bill := ⟨560984689643330172108417582905066065,9765625000000000000000000000000000,65472360819327731092436974789915967⟩

theorem starCheck : Checked starQ starBill := by
  have z0 := starB0
  have z1 := expand (by decide) z0 starB1
  have z2 := expand (by decide) z1 starB2
  have z3 := expand (by decide) z2 starB3
  have z4 := expand (by decide) z3 starB4
  have z5 := expand (by decide) z4 starB5
  have z6 := expand (by decide) z5 starB6
  have z7 := expand (by decide) z6 starB7
  have z8 := expand (by decide) z7 starB8
  have z9 := expand (by decide) z8 starB9
  have z10 := expand (by decide) z9 starB10
  have z11 := expand (by decide) z10 starB11
  have z12 := expand (by decide) z11 starB12
  have z13 := expand (by decide) z12 starB13
  have z14 := expand (by decide) z13 starB14
  have z15 := expand (by decide) z14 starB15
  have z16 := expand (by decide) z15 starB16
  have z17 := expand (by decide) z16 starB17
  have z18 := expand (by decide) z17 starB18
  have z19 := expand (by decide) z18 starB19
  have z20 := expand (by decide) z19 starB20
  have z21 := expand (by decide) z20 starB21
  have z22 := expand (by decide) z21 starB22
  have z23 := expand (by decide) z22 starB23
  have z24 := expand (by decide) z23 starB24
  have z25 := expand (by decide) z24 starB25
  have z26 := expand (by decide) z25 starB26
  have z27 := expand (by decide) z26 starB27
  have z28 := expand (by decide) z27 starB28
  have z29 := expand (by decide) z28 starB29
  have z30 := expand (by decide) z29 starB30
  have z31 := expand (by decide) z30 starB31
  exact ⟨_,z31⟩

end NDCSGeneral.Q3.Thirteen
