import NDCSGeneral.Q3.CellPrices

namespace NDCSGeneral.Q3.Cells
open DP Sieve

/-- j counts all successes, i those outside the marked support.
The exceptional pivot is charged without the possible point singleton. -/
def rankFee (k t j i : Nat) :=
  let n := 2^j
  let x := n + (enough j (k-1) - enough i (k-1))
  2*(2*x-t) + (2*(x+2*n+2*(n-2^i))-t)

def blended (B : List Nat) (k p j : Nat) (mark : Bool) :=
  mass schedule B (fun S => rankFee k (schedule p) (j+S.length) (if mark then 0 else j))

def rankUnit (B : List Nat) (k p : Nat) (w : State) (mark : Bool) :=
  up (fee lastBin (den schedule B * (10*2^B.length)) (2*p-schedule p)
    (fun j => blended B k p j mark) w) (den schedule B)

def scanRank (B : List Nat) (k : Nat) : List Nat → State → Nat × Nat
  | [], _ => (0,0)
  | p::X, w =>
    let z := scanRank B k X (step lastBin (2*p-schedule p) w)
    let x := rankUnit B k p w false
    let y := rankUnit B k p w true
    (x+z.1,max (y-x) z.2)

def earlyRank (k : Nat) (p : Nat) (S : List Nat) := rankFee k (schedule p) S.length 0

def auditRank (k m : Nat) (B : List Nat) : Prop :=
  let z := scanRank B.reverse k (segment m (4096-m)) (start weight lastBin)
  weight * bill schedule (earlyRank k) B [] +
    den schedule B * (z.1 + k*z.2) ≤ den schedule B * (244*10^34)

instance (k m : Nat) (B : List Nat) : Decidable (auditRank k m B) := by
  unfold auditRank; dsimp only; infer_instance

end NDCSGeneral.Q3.Cells
