import NDCSGeneral.Q3.ScanBoth
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def bothBill : Bill := ⟨528655644623874509798479261022716299,0,0⟩

theorem bothCheck : Checked bothQ bothBill := by
  have z0 := bothB0
  have z1 := expand (by decide) z0 bothB1
  have z2 := expand (by decide) z1 bothB2
  have z3 := expand (by decide) z2 bothB3
  have z4 := expand (by decide) z3 bothB4
  have z5 := expand (by decide) z4 bothB5
  have z6 := expand (by decide) z5 bothB6
  have z7 := expand (by decide) z6 bothB7
  have z8 := expand (by decide) z7 bothB8
  have z9 := expand (by decide) z8 bothB9
  have z10 := expand (by decide) z9 bothB10
  have z11 := expand (by decide) z10 bothB11
  have z12 := expand (by decide) z11 bothB12
  have z13 := expand (by decide) z12 bothB13
  have z14 := expand (by decide) z13 bothB14
  have z15 := expand (by decide) z14 bothB15
  have z16 := expand (by decide) z15 bothB16
  have z17 := expand (by decide) z16 bothB17
  have z18 := expand (by decide) z17 bothB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
