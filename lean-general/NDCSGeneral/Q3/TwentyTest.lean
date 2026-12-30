import NDCSGeneral.Q3.TwentyJoin
import NDCSGeneral.Q3.TwentyLaw
import NDCSGeneral.Q3.FourVariants

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid Pure Tail

abbrev Coord := Vec → Nat
def vs (w : Vec) (f : Coord → Nat) :=
  w.a*f Vec.a + w.b*f Vec.b + w.c*f Vec.c + w.d*f Vec.d

def mid (x y : Vec) : Vec :=
  ⟨avg x.a y.a,avg x.b y.b,avg x.c y.c,avg x.d y.d⟩

def base (r u w X : Vec) (k : Nat) := vs w fun e =>
  ((e r-1)*(10-e u)-1)*knot k (e X)
def withY (u w X : Vec) (k : Nat) (Y : Vec) := vs w fun e =>
  (10-e u)*knot k (e X+e Y)
def withZ (r w X : Vec) (k : Nat) (Z : Vec) := vs w fun e =>
  (e r-1)*knot k (e X+e Z)
def withT (w X : Vec) (k : Nat) (T : Vec) := vs w fun e =>
  knot k (e X+3*e T)

def peak (f : Vec → Nat) := ((options false).map f).foldl max 0
def limitAt (r u w X : Vec) (k : Nat) :=
  base r u w X k + peak (withY u w X k) + peak (withZ r w X k) + peak (withT w X k)
def target (r u v w : Vec) := vs w fun e => e r * (11-e u) - e v

def test20 (r u w : Vec) (U : List Nat) (C : Curve) (Z : Nat) :=
  decide (U.length = 20) &&
  U.all (fun a => decide (a ≤ read U 0)) &&
  C.all (fun a => decide (a.1 ≤ 20)) &&
  ((List.range 20).all fun k =>
    decide (curve C (knot k) = read U k) &&
    (options false).all fun X => decide (limitAt r u w X k ≤ read U k)) &&
  ((options false).all fun x => (options false).all fun y => decide (Z ≤ target r u (mid x y) w)) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube < weight * (weight * Z))

end NDCSGeneral.Q3.Twenty
