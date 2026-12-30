import NDCSGeneral.Q3.ScanFork
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def forkBill : Bill := ⟨497892475747733894971810457114764407,31091889880952380952380952380952381,61904761904761904761904761904761904⟩

theorem forkCheck : Checked forkQ forkBill := by
  have z0 := forkB0
  have z1 := expand (by decide) z0 forkB1
  have z2 := expand (by decide) z1 forkB2
  have z3 := expand (by decide) z2 forkB3
  have z4 := expand (by decide) z3 forkB4
  have z5 := expand (by decide) z4 forkB5
  have z6 := expand (by decide) z5 forkB6
  have z7 := expand (by decide) z6 forkB7
  have z8 := expand (by decide) z7 forkB8
  have z9 := expand (by decide) z8 forkB9
  have z10 := expand (by decide) z9 forkB10
  have z11 := expand (by decide) z10 forkB11
  have z12 := expand (by decide) z11 forkB12
  have z13 := expand (by decide) z12 forkB13
  have z14 := expand (by decide) z13 forkB14
  have z15 := expand (by decide) z14 forkB15
  have z16 := expand (by decide) z15 forkB16
  have z17 := expand (by decide) z16 forkB17
  have z18 := expand (by decide) z17 forkB18
  have z19 := expand (by decide) z18 forkB19
  have z20 := expand (by decide) z19 forkB20
  have z21 := expand (by decide) z20 forkB21
  have z22 := expand (by decide) z21 forkB22
  have z23 := expand (by decide) z22 forkB23
  have z24 := expand (by decide) z23 forkB24
  have z25 := expand (by decide) z24 forkB25
  have z26 := expand (by decide) z25 forkB26
  have z27 := expand (by decide) z26 forkB27
  have z28 := expand (by decide) z27 forkB28
  have z29 := expand (by decide) z28 forkB29
  have z30 := expand (by decide) z29 forkB30
  have z31 := expand (by decide) z30 forkB31
  exact ⟨_,z31⟩

end NDCSGeneral.Q3.Thirteen
