import NDCSGeneral.Q3.ScanMeet
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def meetBill : Bill := ⟨891200318520948061356301525838735805,42596726190476190476190476190476191,0⟩

theorem meetCheck : Checked meetQ meetBill := by
  have z0 := meetB0
  have z1 := expand (by decide) z0 meetB1
  have z2 := expand (by decide) z1 meetB2
  have z3 := expand (by decide) z2 meetB3
  have z4 := expand (by decide) z3 meetB4
  have z5 := expand (by decide) z4 meetB5
  have z6 := expand (by decide) z5 meetB6
  have z7 := expand (by decide) z6 meetB7
  have z8 := expand (by decide) z7 meetB8
  have z9 := expand (by decide) z8 meetB9
  have z10 := expand (by decide) z9 meetB10
  have z11 := expand (by decide) z10 meetB11
  have z12 := expand (by decide) z11 meetB12
  have z13 := expand (by decide) z12 meetB13
  have z14 := expand (by decide) z13 meetB14
  have z15 := expand (by decide) z14 meetB15
  have z16 := expand (by decide) z15 meetB16
  have z17 := expand (by decide) z16 meetB17
  have z18 := expand (by decide) z17 meetB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
