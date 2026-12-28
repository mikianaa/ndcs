import NDCSGeneral.Q3.Joint

namespace NDCSGeneral.Q3.DP

def scale4 := 8*10^35

def flat (p m j : Nat) := 2*(2*2^j-m)-duo p
def liftFee (p m r j : Nat) :=
  (2*(2*2^j-m+2^j/r)-duo p) - flat p m j

def quote (s : Trio) (p m r : Nat) (L : List Nat) :=
  let d := 2*p-duo p
  fee lastBin 3 d (flat p m) s.all + up (dot (liftFee p m r) L (lastBin+1)) d

def ordinaryFee (t : Bool) (p : Nat) (s : Trio) :=
  if t then quote s p 0 8 s.two else quote s p 1 4 s.two

def lowerFee (t : Bool) (p : Nat) (s : Trio) :=
  if t then ordinaryFee t p s else quote s p 0 0 s.two

def upperFee (t : Bool) (p : Nat) (s : Trio) :=
  if t then quote s p 0 4 s.two else quote s p 0 2 s.one

structure Wallet where
  plain : Nat
  lower : Nat
  best : Nat
  tr : Trio
deriving DecidableEq

def empty4 : Wallet := ⟨0,0,0,seed scale4⟩

/-- Maxima over no marks, at most the smaller mark, or both in order. -/
def spend (t : Bool) (p : Nat) (w : Wallet) : Wallet :=
  let f := ordinaryFee t p w.tr
  let l := max (w.lower+f) (w.plain+lowerFee t p w.tr)
  ⟨w.plain+f,l,max l (max (w.best+f) (w.lower+upperFee t p w.tr)),move p w.tr⟩

def walk (t : Bool) : List Nat → Wallet → Wallet
  | [], w => w
  | p::X, w => walk t X (spend t p w)

def fits1 (s : State) :=
  (s.law.length == lastBin+1) &&
  (List.range (lastBin+1)).all (fun j => decide (read s.law j ≤ read s1.law j)) &&
  decide (s.bucket ≤ s1.bucket) && decide (s.cube ≤ s1.cube)

def tariff (t : Bool) :=
  if t then 753239208196266967060060323124869433 else 731172974816985875864746495167763306

end NDCSGeneral.Q3.DP
