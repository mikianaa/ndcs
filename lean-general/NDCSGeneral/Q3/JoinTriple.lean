import NDCSGeneral.Q3.ScanTriple
import NDCSGeneral.Q3.RoleJoin

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

def tripleBill : Bill := ⟨814328844823180766354979346266621818,7313292786879501094525257694418629,0⟩

theorem tripleCheck : Checked tripleQ tripleBill := by
  have z0 := tripleB0
  have z1 := expand (by decide) z0 tripleB1
  have z2 := expand (by decide) z1 tripleB2
  have z3 := expand (by decide) z2 tripleB3
  have z4 := expand (by decide) z3 tripleB4
  have z5 := expand (by decide) z4 tripleB5
  have z6 := expand (by decide) z5 tripleB6
  have z7 := expand (by decide) z6 tripleB7
  have z8 := expand (by decide) z7 tripleB8
  have z9 := expand (by decide) z8 tripleB9
  have z10 := expand (by decide) z9 tripleB10
  have z11 := expand (by decide) z10 tripleB11
  have z12 := expand (by decide) z11 tripleB12
  have z13 := expand (by decide) z12 tripleB13
  have z14 := expand (by decide) z13 tripleB14
  have z15 := expand (by decide) z14 tripleB15
  have z16 := expand (by decide) z15 tripleB16
  have z17 := expand (by decide) z16 tripleB17
  have z18 := expand (by decide) z17 tripleB18
  exact ⟨_,z18⟩

end NDCSGeneral.Q3.Thirteen
