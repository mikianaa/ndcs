import NDCSGeneral.Q3.DeepData

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
def trial (p : Nat) : Bool :=
  decide (5 ≤ p) && (Nat.gcd p (fac (min (p-1) 1024)) == 1)

def span20 (b n : Nat) := (List.range' (b+1) n).filter trial

def tick (p : Nat) (m : Bank) :=
  let d := 2*p-(2*p/3)
  Bank.mk (step lastBin d m.st)
    (fill ((2*p/3)) d m.st.law 0 (addAt m.bins 0 (up (2*m.st.bucket) d)))

def walk : List Nat → Bank → Bank
  | [], m => m
  | p::X, m => walk X (tick p m)




end NDCSGeneral.Q3.Further
