import NDCSGeneral.Q3.AfterDP

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid
open After

def fill (t d : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, V => V
  | y::L, j, V =>
    let e := 2*2^j
    let k := t / e
    let b := t % e
    fill t d L (j+1) (if k < 320 then bump (bump V k (up ((e-b)*y) d)) (k+1) (up (b*y) d) else V)

def seed := Meter.mk (start weight lastBin) (List.replicate 320 0)

def tick (p : Nat) (m : Meter) :=
  let d := 2*p-policy p
  Meter.mk (step lastBin d m.st)
    (fill (policy p) d m.st.law 0 (bump m.bins 0 (up (2*m.st.bucket) d)))

def scan : List Nat → Meter → Meter
  | [], m => m
  | p::X, m => scan X (tick p m)



end NDCSGeneral.Q3.Deep
