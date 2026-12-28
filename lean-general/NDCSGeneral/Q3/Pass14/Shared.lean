import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Panel

namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def pick (x y : Nat) : Nat :=
  let m := (mask 707 + x - y) &&& mask 707
  y ^^^ ((y ^^^ x) &&& (m - (m >>> 159)))

def packedPeak (f : Vec → Nat) := ((options false).map f).foldl pick 0

def block (pk : (Vec → Nat) → Nat) (r u : Vec) (f : Fees) (X : Vec) :=
  let a := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => f e (e X+3*e Y)
  let b := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => 3*(10-e u)*f e (e X+e Y)
  let c := fun Y : Vec => vs ⟨1,1,1,1⟩ fun e => 3*(e r-1)*f e (e X+e Y)
  pk (fun Y => b Y + a Y) + pk (fun Y => c Y + a Y) + pk a

def solo (r u v : Vec) (f : Fees) (X : Vec) :=
  vs ⟨3,3,3,3⟩ fun e => ((e r-1)*(10-e u)-e v)*f e (e X)

def fastMax (r u w : Vec) (B : Choice) (T R : Trials) (v : Vec) :=
  let f := Eleven.fee w (schedule B) T R table
  packedPeak fun X => solo r u v f X + block packedPeak r u f X

def billFast (r u w : Vec) (B : Choice) (v : Vec) :=
  (subsets first.reverse (fun T R => fastMax r u w B T R v)) % (radix-1)

def earlyPart (r u w : Vec) (B : Choice) (p : Nat) (L T R : Trials) (v : Vec) (a : Option Vec) :=
  let f := fun e => Eleven.fee (weightAt w (schedule B) L) (schedule B) T R (Grid.hinge 10 (schedule B e p)) e
  let F := fun X => solo r u v f X + block peak r u f X
  match a with
  | some x => if T = [] then F x else peak F
  | none => peak F

def quick (r u w : Vec) (B : Choice) (v x : Vec) (a b c : Option Vec) :=
  earlyPart r u w B 13 [17,19,23] [] [] v (some x) +
  (subsets [13] (fun T R => earlyPart r u w B 17 [19,23] T R v a) +
  (subsets [17,13] (fun T R => earlyPart r u w B 19 [23] T R v b) +
   subsets [19,17,13] (fun T R => earlyPart r u w B 23 [] T R v c)))

def maxCost (r u w : Vec) (B : Choice) (T R : Trials) :=
  fourMax r u zeroW zeroW (Eleven.fee w (schedule B) T R (fun _ => 10^15))

def safe (r u w : Vec) (B : Choice) :=
  707 * subsets first.reverse (maxCost r u w B) < flag

instance (r u w : Vec) (B : Choice) : Decidable (safe r u w B) := by unfold safe; infer_instance

abbrev Prices := List (Vec × Nat)

def checkLate (r u w : Vec) (B : Choice) : Vec × Nat → Bool
  | (v,k) => billFast r u w B v == k

def checkOne (r u w : Vec) (B : Choice) (P : Prices) : Claim → Bool
  | ⟨l,v,x,⟨a,b,c⟩⟩ => decide (l = u) && P.any fun z => decide (z.1 = v ∧
      z.2 + Eleven.scale * quick r u w B v x a b c < 3*Eleven.scale*targetAt r u v w B)

end NDCSGeneral.Q3.Fourteen
