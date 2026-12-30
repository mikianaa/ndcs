import NDCSGeneral.Q3.ScanPair
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def pairBill : Bill := ⟨670502717281436772017067711275225752,43387276785714285714285714285714286,0⟩

theorem pairCheck : Checked pairQ pairBill := by
  have z0 := pairB0
  have z1 := expand (by decide) z0 pairB1
  have z2 := expand (by decide) z1 pairB2
  have z3 := expand (by decide) z2 pairB3
  have z4 := expand (by decide) z3 pairB4
  have z5 := expand (by decide) z4 pairB5
  have z6 := expand (by decide) z5 pairB6
  have z7 := expand (by decide) z6 pairB7
  have z8 := expand (by decide) z7 pairB8
  have z9 := expand (by decide) z8 pairB9
  have z10 := expand (by decide) z9 pairB10
  have z11 := expand (by decide) z10 pairB11
  have z12 := expand (by decide) z11 pairB12
  have z13 := expand (by decide) z12 pairB13
  have z14 := expand (by decide) z13 pairB14
  have z15 := expand (by decide) z14 pairB15
  have z16 := expand (by decide) z15 pairB16
  have z17 := expand (by decide) z16 pairB17
  have z18 := expand (by decide) z17 pairB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
