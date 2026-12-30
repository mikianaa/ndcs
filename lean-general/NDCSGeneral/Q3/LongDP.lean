import NDCSGeneral.Q3.GridSplit

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells

def plan (p : Nat) :=
  if p>262144 then sched p else min (2*p-2) (
  if p<11 then 2 else if p<19 then 6 else if p<23 then 8 else if p<43 then 16 else
  if p<47 then 32 else if p<89 then 36 else if p<163 then 76 else if p<167 then 128 else
  if p<311 then 156 else if p<313 then 256 else if p<587 then 316 else if p<599 then 512 else
  if p<1093 then 636 else if p<1109 then 1024 else if p<2011 then 1276 else
  if p<2039 then 2048 else if p<3000 then 2556 else 2*p/3)

def cost (t n e cutoff : Nat) :=
  2*(2*(n+e)-t)+(2*(5*n+e-cutoff)-t)

def bins := (List.range 25).map fun j => enough j 4

def steep (p j : Nat) :=
  let f := fun k => cost (plan p) (2^k) (read bins k) 2
  35*f j+12*f (j+1)+f (j+2)

def ordinary (p j : Nat) :=
  let t := plan p
  let n := 2^j
  35*cost t n 0 2+12*cost t (2*n) 0 2+cost t (4*n) n 2

def special (p j : Nat) :=
  let t := plan p
  let n := 2^j
  35*cost t n 0 0+12*cost t (2*n) n 0+cost t (4*n) (2*n) 0

structure Meter where
  st : State
  large : Nat
  two : Nat
  peak : Nat
  deriving DecidableEq

def seed : Meter := ⟨start weight lastBin,0,0,0⟩
def unit (p : Nat) (s : State) (g : Nat → Nat → Nat) :=
  fee lastBin 1920 (2*p-plan p) (g p) s
def tick (p : Nat) (m : Meter) : Meter :=
  let a := unit p m.st ordinary
  ⟨step lastBin (2*p-plan p) m.st, m.large + unit p m.st steep,
    m.two+a,max m.peak (unit p m.st special-a)⟩

def scan : List Nat → Meter → Meter
  | [], m => m
  | p::X, m => scan X (tick p m)

end NDCSGeneral.Q3.Wide
