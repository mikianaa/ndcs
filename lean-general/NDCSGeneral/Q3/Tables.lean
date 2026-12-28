import NDCSGeneral.Q3.Sparse

namespace NDCSGeneral.Q3.DP

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def candidate (p : Nat) : Bool :=
  decide (5 ≤ p) && (Nat.gcd p (fac (min (p-1) 512)) == 1)

def segment (b n : Nat) := (List.range' (b+1) n).filter candidate

def sched (p : Nat) :=
  if p ≤ 262144 then
    if p < 5 then 0 else if p < 11 then 2 else if p < 23 then 6 else
    if p < 53 then 16 else if p < 97 then 38 else if p < 191 then 84 else
    if p < 367 then 178 else if p < 691 then 368 else if p < 1301 then 750 else
    if p < 2399 then 1516 else if p < 4253 then 3050 else if p < 7000 then 6120 else
    2*p/3
  else if p ≤ 4194304 then p else p/2

def weight : Nat := 10^36
def lastBin : Nat := 22

def compute := run sched (base sched) lastBin 3

deriving instance DecidableEq for State

def verified (i : Nat) (s t : State) (x y : Nat) :=
  compute (segment (i*4096) 4096) s = (y-x,t) ∧ x ≤ y

instance (i : Nat) (s t : State) (x y : Nat) : Decidable (verified i s t x y) := by
  unfold verified
  infer_instance

end NDCSGeneral.Q3.DP
