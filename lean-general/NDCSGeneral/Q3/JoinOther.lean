import NDCSGeneral.Q3.ScanOther
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def otherBill : Bill := ⟨517823940078541197391355050545081223,0,0⟩

theorem otherCheck : Checked otherQ otherBill := by
  have z0 := otherB0
  have z1 := expand (by decide) z0 otherB1
  have z2 := expand (by decide) z1 otherB2
  have z3 := expand (by decide) z2 otherB3
  have z4 := expand (by decide) z3 otherB4
  have z5 := expand (by decide) z4 otherB5
  have z6 := expand (by decide) z5 otherB6
  have z7 := expand (by decide) z6 otherB7
  have z8 := expand (by decide) z7 otherB8
  have z9 := expand (by decide) z8 otherB9
  have z10 := expand (by decide) z9 otherB10
  have z11 := expand (by decide) z10 otherB11
  have z12 := expand (by decide) z11 otherB12
  have z13 := expand (by decide) z12 otherB13
  have z14 := expand (by decide) z13 otherB14
  have z15 := expand (by decide) z14 otherB15
  have z16 := expand (by decide) z15 otherB16
  have z17 := expand (by decide) z16 otherB17
  have z18 := expand (by decide) z17 otherB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
