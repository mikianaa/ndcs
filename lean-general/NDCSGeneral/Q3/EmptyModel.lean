import NDCSGeneral.Q3.EmptyFee
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

inductive Model where
  | twin (r : Nat) (large : Bool)
  | solo (r s : Nat)
  | wide

def lowCount (k : Model) (j i : Nat) (m : Bool) :=
  match k with
  | .twin r _ => 2^j+2*(enough j r - if m then 0 else enough i r)
  | .solo r s => 2^j+enough j r+enough j s
  | .wide => 2^j+2*enough j 5

def addedCount (k : Model) (j i : Nat) (m : Bool) :=
  let a := 2^j-(if m then 0 else 2^i)
  match k with
  | .twin _ true => 2^j+4*a
  | .twin _ false => 2^j+2*a
  | .solo _ _ => 2*2^j+2*a
  | .wide => 4*2^j

def rowCost (k : Model) (t j i : Nat) (m : Bool) :=
  let x := lowCount k j i m
  3*(2*x-t)+(2*(x+addedCount k j i m)-t)

def normalCost (D : Trials) (k : Model) (p : Nat) (S : Trials) :=
  rowCost k (schedule p) S.length (freeN D S) false

def specialCost (k : Model) (p : Nat) (S : Trials) :=
  rowCost k (schedule p) S.length 0 true

def payCost (D : Trials) (k : Model) (p : Nat) :=
  if p ∈ D then specialCost k p else normalCost D k p

def blendedCost (B : Trials) (k : Model) (t j : Nat) (mark : Bool) :=
  mass schedule B (fun S => rowCost k t (j+S.length) (if mark then 0 else j) mark)

def rankedUnit (B : Trials) (k : Model) (p : Nat) (w : State) (mark : Bool) :=
  up (fee lastBin (den schedule B * (17*2^B.length)) (2*p-schedule p)
    (fun j => blendedCost B k (schedule p) j mark) w) (den schedule B)

def scanCost (B : Trials) (k : Model) : Trials → State → Nat × Nat
  | [], _ => (0,0)
  | p::X, w =>
    let z := scanCost B k X (step lastBin (2*p-schedule p) w)
    let x := rankedUnit B k p w false
    let y := rankedUnit B k p w true
    (x+z.1,max (y-x) z.2)

def invoiceCost (D B : Trials) (k : Model) (X : Trials) (w : State) :=
  let z := scanCost B k X w
  z.1 + spots D X * z.2

def choices : Trials → List Trials
  | [] => [[]]
  | p::L => choices L ++ (choices L).map (p :: ·)

def checkCost (B : Trials) (k : Model) (base inc price : Nat) :=
  (choices B).all fun A =>
    decide (weight*bill schedule (payCost A k) B [] +
      den schedule B*(base+(B.length-A.length)*inc) ≤ den schedule B*(price*10^33))

end NDCSGeneral.Q3.Twelve
