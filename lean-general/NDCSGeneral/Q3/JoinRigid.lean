import NDCSGeneral.Q3.ScanRigid
import NDCSGeneral.Q3.PinJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin

def rigidBill : Bill := ⟨745366283687599988878254354071028075,2450735892881133681382844512655935,0⟩

theorem rigidCheck : Checked rigidQ rigidBill := by
  have z0 := rigidB0
  have z1 := expand (by decide) z0 rigidB1
  have z2 := expand (by decide) z1 rigidB2
  have z3 := expand (by decide) z2 rigidB3
  have z4 := expand (by decide) z3 rigidB4
  have z5 := expand (by decide) z4 rigidB5
  have z6 := expand (by decide) z5 rigidB6
  have z7 := expand (by decide) z6 rigidB7
  have z8 := expand (by decide) z7 rigidB8
  have z9 := expand (by decide) z8 rigidB9
  have z10 := expand (by decide) z9 rigidB10
  have z11 := expand (by decide) z10 rigidB11
  have z12 := expand (by decide) z11 rigidB12
  have z13 := expand (by decide) z12 rigidB13
  have z14 := expand (by decide) z13 rigidB14
  have z15 := expand (by decide) z14 rigidB15
  have z16 := expand (by decide) z15 rigidB16
  have z17 := expand (by decide) z16 rigidB17
  have z18 := expand (by decide) z17 rigidB18
  have z19 := expand (by decide) z18 rigidB19
  have z20 := expand (by decide) z19 rigidB20
  have z21 := expand (by decide) z20 rigidB21
  have z22 := expand (by decide) z21 rigidB22
  have z23 := expand (by decide) z22 rigidB23
  have z24 := expand (by decide) z23 rigidB24
  have z25 := expand (by decide) z24 rigidB25
  have z26 := expand (by decide) z25 rigidB26
  have z27 := expand (by decide) z26 rigidB27
  have z28 := expand (by decide) z27 rigidB28
  have z29 := expand (by decide) z28 rigidB29
  have z30 := expand (by decide) z29 rigidB30
  have z31 := expand (by decide) z30 rigidB31
  have z32 := expand (by decide) z31 rigidB32
  have z33 := expand (by decide) z32 rigidB33
  have z34 := expand (by decide) z33 rigidB34
  have z35 := expand (by decide) z34 rigidB35
  have z36 := expand (by decide) z35 rigidB36
  have z37 := expand (by decide) z36 rigidB37
  have z38 := expand (by decide) z37 rigidB38
  have z39 := expand (by decide) z38 rigidB39
  have z40 := expand (by decide) z39 rigidB40
  have z41 := expand (by decide) z40 rigidB41
  have z42 := expand (by decide) z41 rigidB42
  have z43 := expand (by decide) z42 rigidB43
  have z44 := expand (by decide) z43 rigidB44
  have z45 := expand (by decide) z44 rigidB45
  have z46 := expand (by decide) z45 rigidB46
  have z47 := expand (by decide) z46 rigidB47
  exact ⟨_,z47⟩

end Pin

end NDCSGeneral.Q3.Thirteen
