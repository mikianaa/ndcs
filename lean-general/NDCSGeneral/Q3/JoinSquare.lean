import NDCSGeneral.Q3.ScanSquare
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def squareBill : Bill := ⟨403572523887960041740778089889526436,15905959902571450416394845779502903,0⟩

theorem squareCheck : Checked squareQ squareBill := by
  have z0 := squareB0
  have z1 := expand (by decide) z0 squareB1
  have z2 := expand (by decide) z1 squareB2
  have z3 := expand (by decide) z2 squareB3
  have z4 := expand (by decide) z3 squareB4
  have z5 := expand (by decide) z4 squareB5
  have z6 := expand (by decide) z5 squareB6
  have z7 := expand (by decide) z6 squareB7
  have z8 := expand (by decide) z7 squareB8
  have z9 := expand (by decide) z8 squareB9
  have z10 := expand (by decide) z9 squareB10
  have z11 := expand (by decide) z10 squareB11
  have z12 := expand (by decide) z11 squareB12
  have z13 := expand (by decide) z12 squareB13
  have z14 := expand (by decide) z13 squareB14
  have z15 := expand (by decide) z14 squareB15
  have z16 := expand (by decide) z15 squareB16
  have z17 := expand (by decide) z16 squareB17
  have z18 := expand (by decide) z17 squareB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
