import NDCSGeneral.Q3.RoleCards
import NDCSGeneral.Q3.JoinHigh
import NDCSGeneral.Q3.JoinPair
import NDCSGeneral.Q3.JoinFork
import NDCSGeneral.Q3.JoinTight
import NDCSGeneral.Q3.JoinSquare
import NDCSGeneral.Q3.JoinDual
import NDCSGeneral.Q3.JoinMeet
import NDCSGeneral.Q3.JoinMany

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

theorem cross_high {A B : Trials} (x : A.length = 0) (y : B.length = 0) :
    Priced (price highQ.k (paint A B)) (733*10^33) :=
  paint_price highCheck (ranked4 (a := 0) (b := 0) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_pair {A B : Trials} (x : A.length = 2) (y : B.length = 0) :
    Priced (price pairQ.k (paint A B)) (899*10^33) :=
  paint_price pairCheck (ranked4 (a := 1) (b := 1) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_fork {A B : Trials} (x : A.length = 2) (y : B.length = 1) :
    Priced (price forkQ.k (paint A B)) (794*10^33) :=
  paint_price forkCheck (ranked4 (a := 4) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_tight {A B : Trials} (x : A.length = 2) (y : B.length = 1) :
    Priced (price tightQ.k (paint A B)) (614*10^33) :=
  paint_price tightCheck (ranked4 (a := 4) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_square {A B : Trials} (x : A.length = 4) (y : B.length = 0) :
    Priced (price squareQ.k (paint A B)) (614*10^33) :=
  paint_price squareCheck (ranked4 (a := 1) (b := 1) (c := 1) (d := 1) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_dual {A B : Trials} (x : A.length = 2) (y : B.length = 1) :
    Priced (price dualQ.k (paint A B)) (1032*10^33) :=
  paint_price dualCheck (ranked4 (a := 4) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_meet {A B : Trials} (x : A.length = 2) (y : B.length = 0) :
    Priced (price meetQ.k (paint A B)) (1330*10^33) :=
  paint_price meetCheck (ranked4 (a := 1) (b := 1) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem cross_many {A B : Trials} (x : A.length = 3) (y : B.length = 0) :
    Priced (price manyQ.k (paint A B)) (1601*10^33) :=
  paint_price manyCheck (ranked4 (a := 1) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

end NDCSGeneral.Q3.Thirteen
