import NDCSGeneral.Q3.Pass05

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three

def plan (p : Nat) :=
  if p > 262144 then sched p else min (2*p-2) (
  if p < 17 then 6 else if p < 19 then 10 else if p < 29 then 12 else
  if p < 41 then 20 else if p < 47 then 24 else if p < 53 then 32 else
  if p < 73 then 40 else if p < 97 then 48 else if p < 139 then 80 else
  if p < 173 then 96 else if p < 179 then 128 else if p < 263 then 160 else
  if p < 331 then 192 else if p < 499 then 320 else if p < 613 then 384 else
  if p < 619 then 512 else if p < 929 then 640 else if p < 1151 then 768 else
  if p < 1153 then 1024 else if p < 1709 then 1280 else if p < 2083 then 1536 else
  if p < 2111 then 2048 else if p < 3000 then 2560 else 2*p/3)

def bump : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | v::V, 0, a => (v+a)::V
  | v::V, k+1, a => v::bump V k a

def fill (t d : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, V => V
  | y::L, j, V =>
    let e := 2*2^j
    let k := t / e
    let b := t % e
    fill t d L (j+1) (if k < 10 then bump (bump V k (up ((e-b)*y) d)) (k+1) (up (b*y) d) else V)

structure Meter where
  st : State
  bins : List Nat
  deriving DecidableEq

def seed := Meter.mk (start weight lastBin) (List.replicate 10 0)

def tick (p : Nat) (m : Meter) :=
  let d := 2*p-plan p
  Meter.mk (step lastBin d m.st)
    (fill (plan p) d m.st.law 0 (bump m.bins 0 (up (2*m.st.bucket) d)))

def scan : List Nat → Meter → Meter
  | [], m => m
  | p::X, m => scan X (tick p m)

end NDCSGeneral.Q3.Grid
