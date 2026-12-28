import NDCSGeneral.Q3.DeepDP

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid After

abbrev Banks := List (List Nat)
def addAt : Banks → Nat → Nat → Banks
  | [], _, _ => []
  | V::B, k, a => if k < V.length then bump V k a :: B else V :: addAt B (k-V.length) a

structure Bank where
  st : State
  bins : Banks
  deriving DecidableEq

def flat (b : Bank) : Meter := ⟨b.st,b.bins.flatten⟩
def fill (t d : Nat) : List Nat → Nat → Banks → Banks
  | [], _, V => V
  | y::L, j, V =>
    let e := 2*2^j
    let k := t / e
    let b := t % e
    fill t d L (j+1) (if k < 320 then addAt (addAt V k (up ((e-b)*y) d)) (k+1) (up (b*y) d) else V)

def seed := Bank.mk (start weight lastBin) (List.replicate 40 (List.replicate 8 0))

def tick (p : Nat) (m : Bank) :=
  let d := 2*p-policy p
  Bank.mk (step lastBin d m.st)
    (fill (policy p) d m.st.law 0 (addAt m.bins 0 (up (2*m.st.bucket) d)))

def scan : List Nat → Bank → Bank
  | [], m => m
  | p::X, m => scan X (tick p m)



end NDCSGeneral.Q3.Blocked
