import NDCSGeneral.Q3.CellPrices

namespace NDCSGeneral.Q3.Cells
open DP Sieve

def baseCost (t n : Nat) := 3*(2*n-t)+(6*n-t)+(10*n-t)

def addition (t n x : Nat) :=
  2*((2*(n+x)-t)-(2*n-t))+((2*(5*n+x)-t)-(10*n-t))

def fixedFee (p j : Nat) :=
  48 * baseCost (schedule p) (2^j) + addition (schedule p) (4*2^j) (2^j)

def flexFee (p j : Nat) :=
  if p=7 then 0 else 8 * addition (schedule p) (2*2^j) (2^j)

def meter2 : List Nat → State → Nat × Nat
  | [], _ => (0,0)
  | p::X, s =>
    let d := 2*p-schedule p
    let z := meter2 X (step lastBin d s)
    (fee lastBin 540 d (fixedFee p) s + z.1,max (fee lastBin 24 d (flexFee p) s) z.2)

set_option maxRecDepth 40000
set_option maxHeartbeats 15000000

theorem meter2_ok :
    let z := meter2 (segment 5 4091) (start weight lastBin)
    z.1 ≤ 48*(4695*10^33) ∧ z.2 ≤ 48*(42*10^33) := by decide +kernel

end NDCSGeneral.Q3.Cells
