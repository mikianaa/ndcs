import NDCSGeneral.Q3.GridSplit

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

structure Kind where
  k : Nat
  base : Nat
  add : Nat

def yes7 : Kind := ⟨2,10,1⟩
def no7 : Kind := ⟨3,5,1⟩
def both7 : Kind := ⟨3,10,2⟩

def delta (t n x : Nat) := (2*(n+x)-t)-(2*n-t)
def least (i : Nat) := if i=1 then 13 else if i=2 then 17 else 19
def bumpFee (u : Kind) (i p j : Nat) :=
  if p < least i then 0 else delta (plan p) (u.base*2^i*2^j) (u.add*2^j)

structure Account where
  sum : Nat
  peak : Nat
  deriving DecidableEq

def chargeFee (u : Kind) (i p : Nat) (s : State) :=
  fee lastBin u.add (2*p-plan p) (bumpFee u i p) s

def update (u : Kind) (p : Nat) (s : State) (a : Account) : Account :=
  ⟨a.sum + chargeFee u u.k p s, max a.peak (chargeFee u (u.k-1) p s)⟩

structure Register where
  st : State
  a : Account
  b : Account
  c : Account
  deriving DecidableEq

def fresh : Register := ⟨start weight lastBin,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
def advanceReg (p : Nat) (r : Register) : Register :=
  ⟨step lastBin (2*p-plan p) r.st,update yes7 p r.st r.a,update no7 p r.st r.b,update both7 p r.st r.c⟩
def walk : List Nat → Register → Register
  | [], r => r
  | p::X,r => walk X (advanceReg p r)

end NDCSGeneral.Q3.Grid
