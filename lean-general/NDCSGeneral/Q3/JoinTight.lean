import NDCSGeneral.Q3.ScanTight
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def tightBill : Bill := ⟨497892475747733894971810457114764407,9805617559523809523809523809523811,16889809425736064797557025148840591⟩

theorem tightCheck : Checked tightQ tightBill := by
  have z0 := tightB0
  have z1 := expand (by decide) z0 tightB1
  have z2 := expand (by decide) z1 tightB2
  have z3 := expand (by decide) z2 tightB3
  have z4 := expand (by decide) z3 tightB4
  have z5 := expand (by decide) z4 tightB5
  have z6 := expand (by decide) z5 tightB6
  have z7 := expand (by decide) z6 tightB7
  have z8 := expand (by decide) z7 tightB8
  have z9 := expand (by decide) z8 tightB9
  have z10 := expand (by decide) z9 tightB10
  have z11 := expand (by decide) z10 tightB11
  have z12 := expand (by decide) z11 tightB12
  have z13 := expand (by decide) z12 tightB13
  have z14 := expand (by decide) z13 tightB14
  have z15 := expand (by decide) z14 tightB15
  have z16 := expand (by decide) z15 tightB16
  have z17 := expand (by decide) z16 tightB17
  have z18 := expand (by decide) z17 tightB18
  have z19 := expand (by decide) z18 tightB19
  have z20 := expand (by decide) z19 tightB20
  have z21 := expand (by decide) z20 tightB21
  have z22 := expand (by decide) z21 tightB22
  have z23 := expand (by decide) z22 tightB23
  have z24 := expand (by decide) z23 tightB24
  have z25 := expand (by decide) z24 tightB25
  have z26 := expand (by decide) z25 tightB26
  have z27 := expand (by decide) z26 tightB27
  have z28 := expand (by decide) z27 tightB28
  have z29 := expand (by decide) z28 tightB29
  have z30 := expand (by decide) z29 tightB30
  have z31 := expand (by decide) z30 tightB31
  exact ⟨_,z31⟩

end NDCSGeneral.Q3.Thirteen
