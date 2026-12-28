import NDCSGeneral.Q3.Pass06

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid

def policy (p : Nat) :=
  if p > 262144 then sched p else min (2*p-2) (
  if p < 17 then 8 else if p < 19 then 10 else if p < 29 then 12 else if p < 41 then 20 else if p < 53 then 24 else if p < 73 then 40 else if p < 97 then 48 else if p < 139 then 80 else if p < 179 then 96 else if p < 269 then 160 else if p < 337 then 192 else if p < 347 then 256 else if p < 509 then 320 else if p < 641 then 384 else if p < 643 then 512 else if p < 983 then 640 else if p < 1213 then 768 else if p < 1229 then 1024 else if p < 1871 then 1280 else if p < 2309 then 1536 else if p < 2347 then 2048 else if p < 3557 then 2560 else if p < 4391 then 3072 else if p < 4441 then 4096 else if p < 6689 then 5120 else if p < 8209 then 6144 else if p < 8291 then 8192 else if p < 12000 then 10240 else 2*p/3)

def fill (t d : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, V => V
  | y::L, j, V =>
    let e := 2*2^j
    let k := t / e
    let b := t % e
    fill t d L (j+1) (if k < 20 then bump (bump V k (up ((e-b)*y) d)) (k+1) (up (b*y) d) else V)

def seed := Meter.mk (start weight lastBin) (List.replicate 20 0)

def tick (p : Nat) (m : Meter) :=
  let d := 2*p-policy p
  Meter.mk (step lastBin d m.st)
    (fill (policy p) d m.st.law 0 (bump m.bins 0 (up (2*m.st.bucket) d)))

def scan : List Nat → Meter → Meter
  | [], m => m
  | p::X, m => scan X (tick p m)


end NDCSGeneral.Q3.Twenty
