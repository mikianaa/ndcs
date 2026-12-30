import NDCSGeneral.Q3.ScanDual
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def dualBill : Bill := ⟨607125066420678740713633450825601119,39099702380952380952380952380952381,62613248424369747899159663865546219⟩

theorem dualCheck : Checked dualQ dualBill := by
  have z0 := dualB0
  have z1 := expand (by decide) z0 dualB1
  have z2 := expand (by decide) z1 dualB2
  have z3 := expand (by decide) z2 dualB3
  have z4 := expand (by decide) z3 dualB4
  have z5 := expand (by decide) z4 dualB5
  have z6 := expand (by decide) z5 dualB6
  have z7 := expand (by decide) z6 dualB7
  have z8 := expand (by decide) z7 dualB8
  have z9 := expand (by decide) z8 dualB9
  have z10 := expand (by decide) z9 dualB10
  have z11 := expand (by decide) z10 dualB11
  have z12 := expand (by decide) z11 dualB12
  have z13 := expand (by decide) z12 dualB13
  have z14 := expand (by decide) z13 dualB14
  have z15 := expand (by decide) z14 dualB15
  have z16 := expand (by decide) z15 dualB16
  have z17 := expand (by decide) z16 dualB17
  have z18 := expand (by decide) z17 dualB18
  have z19 := expand (by decide) z18 dualB19
  have z20 := expand (by decide) z19 dualB20
  have z21 := expand (by decide) z20 dualB21
  have z22 := expand (by decide) z21 dualB22
  have z23 := expand (by decide) z22 dualB23
  have z24 := expand (by decide) z23 dualB24
  have z25 := expand (by decide) z24 dualB25
  have z26 := expand (by decide) z25 dualB26
  have z27 := expand (by decide) z26 dualB27
  have z28 := expand (by decide) z27 dualB28
  have z29 := expand (by decide) z28 dualB29
  have z30 := expand (by decide) z29 dualB30
  have z31 := expand (by decide) z30 dualB31
  exact ⟨_,z31⟩

end NDCSGeneral.Q3.Thirteen
