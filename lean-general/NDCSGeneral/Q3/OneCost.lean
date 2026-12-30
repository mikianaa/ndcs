import NDCSGeneral.Q3.CellPrices

namespace NDCSGeneral.Q3.Cells
open DP Sieve

def longPrice (t x : Nat) := 2*(2*x-t)+(6*x-t)

def ordinary (p j : Nat) :=
  10 * longPrice (schedule p) (2^j) + 2 * longPrice (schedule p) (3*2^j)

def extraCost (j : Nat) := 140*2^j

def meter : List Nat → State → Nat × Nat
  | [], _ => (0,0)
  | p::X, s =>
    let d := 2*p-schedule p
    let z := meter X (step lastBin d s)
    (fee lastBin 80 d (ordinary p) s + z.1,max (fee lastBin 70 d extraCost s) z.2)

set_option maxRecDepth 40000
set_option maxHeartbeats 15000000

theorem meter_ok :
    let z := meter (segment 7 4089) (start weight lastBin)
    z.1 ≤ 181*10^35 ∧ z.2 ≤ 10*weight := by decide +kernel

end NDCSGeneral.Q3.Cells
