import NDCSGeneral.Q3.RoleCost

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
def dualQ : Quote := ⟨⟨2,2,2⟩,pattern 4 1 1 0,4⟩
def meetQ : Quote := ⟨⟨1,1,1⟩,pattern 1 1 0 0,1⟩
def manyQ : Quote := ⟨⟨1,1,1⟩,pattern 1 1 1 0,1⟩
def tightQ : Quote := ⟨⟨10,2,2⟩,pattern 4 1 1 0,4⟩
def squareQ : Quote := ⟨⟨10,2,2⟩,pattern 1 1 1 1,1⟩
def rawQ : Quote := ⟨⟨10,0,0⟩,pattern 0 0 0 0,0⟩
def quadQ : Quote := ⟨⟨1,1,1⟩,pattern 1 1 1 1,1⟩
def onlyQ : Quote := ⟨⟨10,10,1⟩,pattern 1 1 0 0,1⟩
def freeQ : Quote := ⟨⟨0,0,0⟩,pattern 0 0 0 0,0⟩
def shyQ : Quote := ⟨⟨10,1,1⟩,pattern 1 1 0 0,1⟩

end NDCSGeneral.Q3.Thirteen
