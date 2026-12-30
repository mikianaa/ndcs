import NDCSGeneral.Q3.ScanMix
import NDCSGeneral.Q3.PinJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin

def mixBill : Bill := ⟨618541374215756849559089567716834522,11287822420634920634920634920634921,68346974206349206349206349206349207⟩

theorem mixCheck : Checked mixQ mixBill := by
  have z0 := mixB0
  have z1 := expand (by decide) z0 mixB1
  have z2 := expand (by decide) z1 mixB2
  have z3 := expand (by decide) z2 mixB3
  have z4 := expand (by decide) z3 mixB4
  have z5 := expand (by decide) z4 mixB5
  have z6 := expand (by decide) z5 mixB6
  have z7 := expand (by decide) z6 mixB7
  have z8 := expand (by decide) z7 mixB8
  have z9 := expand (by decide) z8 mixB9
  have z10 := expand (by decide) z9 mixB10
  have z11 := expand (by decide) z10 mixB11
  have z12 := expand (by decide) z11 mixB12
  have z13 := expand (by decide) z12 mixB13
  have z14 := expand (by decide) z13 mixB14
  have z15 := expand (by decide) z14 mixB15
  have z16 := expand (by decide) z15 mixB16
  have z17 := expand (by decide) z16 mixB17
  have z18 := expand (by decide) z17 mixB18
  have z19 := expand (by decide) z18 mixB19
  have z20 := expand (by decide) z19 mixB20
  have z21 := expand (by decide) z20 mixB21
  have z22 := expand (by decide) z21 mixB22
  have z23 := expand (by decide) z22 mixB23
  have z24 := expand (by decide) z23 mixB24
  have z25 := expand (by decide) z24 mixB25
  have z26 := expand (by decide) z25 mixB26
  have z27 := expand (by decide) z26 mixB27
  have z28 := expand (by decide) z27 mixB28
  have z29 := expand (by decide) z28 mixB29
  have z30 := expand (by decide) z29 mixB30
  have z31 := expand (by decide) z30 mixB31
  have z32 := expand (by decide) z31 mixB32
  have z33 := expand (by decide) z32 mixB33
  have z34 := expand (by decide) z33 mixB34
  have z35 := expand (by decide) z34 mixB35
  have z36 := expand (by decide) z35 mixB36
  have z37 := expand (by decide) z36 mixB37
  have z38 := expand (by decide) z37 mixB38
  have z39 := expand (by decide) z38 mixB39
  have z40 := expand (by decide) z39 mixB40
  have z41 := expand (by decide) z40 mixB41
  have z42 := expand (by decide) z41 mixB42
  have z43 := expand (by decide) z42 mixB43
  have z44 := expand (by decide) z43 mixB44
  have z45 := expand (by decide) z44 mixB45
  have z46 := expand (by decide) z45 mixB46
  have z47 := expand (by decide) z46 mixB47
  exact ⟨_,z47⟩

end Pin

end NDCSGeneral.Q3.Thirteen
