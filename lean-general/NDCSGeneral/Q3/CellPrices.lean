import NDCSGeneral.Q3.FiveTargets
import NDCSGeneral.Q3.Widths

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

def schedule (p : Nat) :=
  if 262144 < p then sched p else min (2*p-2) (
  if p < 11 then 2 else
  if p < 17 then 6 else
  if p < 23 then 10 else
  if p < 29 then 12 else
  if p < 41 then 22 else
  if p < 53 then 24 else
  if p < 59 then 30 else
  if p < 79 then 46 else
  if p < 97 then 48 else
  if p < 103 then 62 else
  if p < 107 then 64 else
  if p < 149 then 94 else
  if p < 179 then 96 else
  if p < 193 then 126 else
  if p < 197 then 128 else
  if p < 277 then 190 else
  if p < 331 then 192 else
  if p < 359 then 254 else
  if p < 367 then 256 else
  if p < 509 then 382 else
  if p < 607 then 384 else
  if p < 659 then 510 else
  if p < 673 then 512 else
  if p < 929 then 766 else
  if p < 1087 then 768 else
  if p < 1171 then 1022 else
  if p < 1187 then 1024 else
  if p < 1579 then 1534 else
  if p < 3000 then 1536 else 2*p/3)

def enough : Nat → Nat → Nat
  | 0, k => if k=0 then 1 else 0
  | j+1, k => enough j k + enough j (k-1)

def sixFee (p j : Nat) :=
  let n := 2^j
  let f := fun h => 2*h-schedule p
  2*f n + f (3*n) + 2*f (2*n-1) + f (6*n-1)

def fiveFee (p j : Nat) :=
  let n := 2^j
  let f := fun h => 2*h-schedule p
  let b := n + enough j 4
  f n + f (3*n) + 2*f b + f (b+4*n)

def dual : List Nat → State → Nat × Nat × State
  | [], s => (0,0,s)
  | p::X, s =>
    let d := 2*p-schedule p
    let z := dual X (step lastBin d s)
    (fee lastBin 36 d (sixFee p) s + z.1,
     fee lastBin 30 d (fiveFee p) s + z.2.1,z.2.2)

end NDCSGeneral.Q3.Cells
