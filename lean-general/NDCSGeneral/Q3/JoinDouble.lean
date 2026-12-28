import NDCSGeneral.Q3.ScanDouble
import NDCSGeneral.Q3.PinJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin

def doubleBill : Bill := ⟨483242800969307747868297540424620147,62803819444444444444444444444444445,0⟩

theorem doubleCheck : Checked doubleQ doubleBill := by
  have z0 := doubleB0
  have z1 := expand (by decide) z0 doubleB1
  have z2 := expand (by decide) z1 doubleB2
  have z3 := expand (by decide) z2 doubleB3
  have z4 := expand (by decide) z3 doubleB4
  have z5 := expand (by decide) z4 doubleB5
  have z6 := expand (by decide) z5 doubleB6
  have z7 := expand (by decide) z6 doubleB7
  have z8 := expand (by decide) z7 doubleB8
  have z9 := expand (by decide) z8 doubleB9
  have z10 := expand (by decide) z9 doubleB10
  have z11 := expand (by decide) z10 doubleB11
  have z12 := expand (by decide) z11 doubleB12
  have z13 := expand (by decide) z12 doubleB13
  have z14 := expand (by decide) z13 doubleB14
  have z15 := expand (by decide) z14 doubleB15
  have z16 := expand (by decide) z15 doubleB16
  have z17 := expand (by decide) z16 doubleB17
  have z18 := expand (by decide) z17 doubleB18
  have z19 := expand (by decide) z18 doubleB19
  have z20 := expand (by decide) z19 doubleB20
  have z21 := expand (by decide) z20 doubleB21
  have z22 := expand (by decide) z21 doubleB22
  have z23 := expand (by decide) z22 doubleB23
  have z24 := expand (by decide) z23 doubleB24
  have z25 := expand (by decide) z24 doubleB25
  have z26 := expand (by decide) z25 doubleB26
  have z27 := expand (by decide) z26 doubleB27
  have z28 := expand (by decide) z27 doubleB28
  have z29 := expand (by decide) z28 doubleB29
  have z30 := expand (by decide) z29 doubleB30
  have z31 := expand (by decide) z30 doubleB31
  have z32 := expand (by decide) z31 doubleB32
  have z33 := expand (by decide) z32 doubleB33
  have z34 := expand (by decide) z33 doubleB34
  have z35 := expand (by decide) z34 doubleB35
  have z36 := expand (by decide) z35 doubleB36
  have z37 := expand (by decide) z36 doubleB37
  have z38 := expand (by decide) z37 doubleB38
  have z39 := expand (by decide) z38 doubleB39
  have z40 := expand (by decide) z39 doubleB40
  have z41 := expand (by decide) z40 doubleB41
  have z42 := expand (by decide) z41 doubleB42
  have z43 := expand (by decide) z42 doubleB43
  have z44 := expand (by decide) z43 doubleB44
  have z45 := expand (by decide) z44 doubleB45
  have z46 := expand (by decide) z45 doubleB46
  have z47 := expand (by decide) z46 doubleB47
  exact ⟨_,z47⟩

end Pin

end NDCSGeneral.Q3.Thirteen
