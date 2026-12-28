import NDCSGeneral.Q3.Duo

namespace NDCSGeneral.Q3.DP

inductive Case4 where
  | centre | rank | pair | side | full | less
deriving DecidableEq

open Case4

def units (m : Case4) (x y : Bool) (n : Nat) :=
  match m with
  | centre => if y then 2*n else n
  | rank => if x then 2*n-1+(n/2-1) else 2*n-1
  | pair => if x then (if y then 2*n+n/4 else 2*n) else (if y then n+n/2 else n)
  | side => if x then 2*n-1+n/2 else 2*n-1
  | full => 3*n
  | less => 3*n-1

def amount (m : Case4) (p : Nat) (x y : Bool) (j : Nat) :=
  2*units m x y (2^j)-sched p

def mixed (m : Case4) (p j : Nat) :=
  60*amount m p false false j + 20*amount m p true false (j+1) +
  12*amount m p false true (j+1) + 4*amount m p true true (j+2)

def unitPrice (m : Case4) (p : Nat) (s : State) :=
  up (fee lastBin 450 (2*p-sched p) (mixed m p) s) 96

structure Totals where
  st : State
  zc : Nat
  zr : Nat
  zp : Nat
  high : Nat
  low : Nat
deriving DecidableEq

def blank : Totals := ⟨start weight lastBin,0,0,0,0,0⟩

def accrue (p : Nat) (w : Totals) : Totals :=
  let c := unitPrice centre p w.st
  let r := unitPrice rank p w.st
  let e := unitPrice pair p w.st
  let h := unitPrice less p w.st
  ⟨step lastBin (2*p-sched p) w.st,w.zc+c,w.zr+r,w.zp+e,
    max w.high (max (unitPrice full p w.st-c) (max (h-r) (h-e))),
    max w.low (unitPrice side p w.st-e)⟩

def tab : List Nat → Totals → Totals
  | [], w => w
  | p::X,w => tab X (accrue p w)

def total (m : Case4) (w : Totals) :=
  match m with
  | centre => w.zc
  | rank => w.zr
  | _ => w.zp

def mainCredit (m : Case4) := if m=centre then 42*10^34 else 25*10^34
def sideCredit (m : Case4) := if m=pair then 12*10^33 else 0
def smallPrice (m : Case4) := up (weight*(if m=centre then 4 else if m=rank then 8 else 12)) 96

end NDCSGeneral.Q3.DP
