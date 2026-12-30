import NDCSGeneral.Q3.TripleGroups
namespace NDCSGeneral.Q3.Eleven.Factor
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000


def initial3 (r u v : Vec) (f : Fees) (t : Trio) :=
  let F := fun e : Coord =>
    let a := e r - 1
    let b := 11-e u-1
    let x := e t.1
    (a*b-e v)*f e x + b*f e (x+e t.2.1) + a*f e (x+e t.2.2)
  F Vec.a + F Vec.b + (F Vec.c + F Vec.d)

def fourth (f : Fees) (W S : Vec) :=
  f Vec.a (W.a+S.a) + f Vec.b (W.b+S.b) + (f Vec.c (W.c+S.c) + f Vec.d (W.d+S.d))

def suggest (x y : Nat) : Nat :=
  let m := ((mask 707 + x - y) &&& mask 707) >>> 159
  y ^^^ ((y ^^^ x) &&& ((m <<< 159)-m))

def checkGroup (r u v : Vec) (f : Fees) (U : Nat) (g : Vec × List Trio) :=
  let a := (g.2.map (initial3 r u v f)).foldl suggest 0 + mask 707
  marked 707 a &&
    (g.2.all fun t => marked 707 (a - initial3 r u v f t)) &&
    ((options false).all fun S =>
      let d := U - fourth f g.1 S
      marked 707 d && marked 707 (d - (a - mask 707)))

def receipt (r u v w : Vec) (B : Choice) (T R : Trials) (U c : Nat) :=
  groups.all (checkGroup r u v (fee w (schedule B) T R table) U) &&
  marked 707 U &&
  decide (contribution r u v w (schedule B) T R (fun _ => 10^15)
    zeroW zeroW zeroW zeroW ≤ flag) &&
  (cost 707 U == c)

end NDCSGeneral.Q3.Eleven.Factor
