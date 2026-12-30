import NDCSGeneral.Q3.RoleCards
import NDCSGeneral.Q3.JoinHigh
import NDCSGeneral.Q3.JoinTriple
import NDCSGeneral.Q3.JoinPair
import NDCSGeneral.Q3.JoinFork
import NDCSGeneral.Q3.JoinTriangle
import NDCSGeneral.Q3.JoinStar
import NDCSGeneral.Q3.JoinLarge

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

theorem high_price {A B : Trials} (x : A.length = 0) (y : B.length = 0) :
    Priced (price highQ.k (paint A B)) singleLimit :=
  paint_price highCheck (ranked4 (a := 0) (b := 0) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem triple_price {A B : Trials} (x : A.length = 3) (y : B.length = 0) :
    Priced (price tripleQ.k (paint A B)) singleLimit :=
  paint_price tripleCheck (ranked4 (a := 1) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem pair_price {A B : Trials} (x : A.length = 2) (y : B.length = 0) :
    Priced (price pairQ.k (paint A B)) singleLimit :=
  paint_price pairCheck (ranked4 (a := 1) (b := 1) (c := 0) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem fork_price {A B : Trials} (x : A.length = 2) (y : B.length = 1) :
    Priced (price forkQ.k (paint A B)) singleLimit :=
  paint_price forkCheck (ranked4 (a := 4) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem triangle_price {A B : Trials} (x : A.length = 3) (y : B.length = 0) :
    Priced (price triangleQ.k (paint A B)) singleLimit :=
  paint_price triangleCheck (ranked4 (a := 1) (b := 1) (c := 1) (d := 0) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem star_price {A B : Trials} (x : A.length = 3) (y : B.length = 1) :
    Priced (price starQ.k (paint A B)) singleLimit :=
  paint_price starCheck (ranked4 (a := 4) (b := 1) (c := 1) (d := 1) rfl (by decide) (by decide))
    (by decide +kernel) x y (by rw [x,y]; decide)

theorem large_price {p : Nat} (h : 11 ≤ p) : Priced (price largeQ.k (paint [p] [])) largeLimit :=
  checked_price (cut := true) (large_ready h) largeCheck (paint_budget [p] [])
    (by intro _; simp [paint,show 5 ≠ p by omega,show 7 ≠ p by omega]) (by decide +kernel)

end NDCSGeneral.Q3.Thirteen
