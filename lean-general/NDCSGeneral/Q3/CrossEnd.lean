import NDCSGeneral.Q3.RoleCards
import NDCSGeneral.Q3.JoinRaw
import NDCSGeneral.Q3.JoinShy

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

theorem cross_raw {A B : Trials} (x : A.length = 0) (y : B.length = 0) :
    Priced (price rawQ.k (paint A B)) (1351*10^33) :=
  paint_price rawCheck (ranked4 (a := 0) (b := 0) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_shy {A B : Trials} (x : A.length = 2) (y : B.length = 0) :
    Priced (price shyQ.k (paint A B)) (779*10^33) :=
  paint_price shyCheck (ranked4 (a := 1) (b := 1) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

end NDCSGeneral.Q3.Thirteen
