import NDCSGeneral.Q3.RoleCost

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000


structure Kind where
  left : Scheme
  right : Scheme
  min : Nat

def loss (k : Kind) (y : Nat) := if y < k.min then 1 else 0
def amount (k : Kind) (t j y : Nat) (L : Trials) :=
  2*(2*2^(j+L.length) - loss k y + tally k.left j L 0 y + tally k.right j L 0 y)-t

def price (k : Kind) (f : Nat → Nat) (p : Nat) (S : Trials) :=
  amount k (schedule p) 0 (f p) (S.map f)

structure Quote where
  k : Kind
  ref : Nat → Nat
  top : Nat

def mix (q : Quote) (t y j : Nat) :=
  mass schedule head4.reverse (fun S => amount q.k t j y (S.map q.ref))

def unit (q : Quote) (p : Nat) (w : State) (y : Nat) :=
  up (fee lastBin (den schedule head4 * (4*2^head4.length)) (2*p-schedule p)
    (mix q (schedule p) y) w) (den schedule head4)

structure Bill where
  base : Nat
  add1 : Nat
  add4 : Nat
  deriving DecidableEq

def merge (a b : Bill) : Bill := ⟨a.base+b.base,max a.add1 b.add1,max a.add4 b.add4⟩

def point (q : Quote) (p : Nat) (w : State) : Bill :=
  let a := unit q p w 0
  ⟨a, if 1 ≤ q.top then unit q p w 1-a else 0, if 4 ≤ q.top then unit q p w 4-a else 0⟩

def scan (q : Quote) : Trials → State → Bill × State
  | [], w => (⟨0,0,0⟩,w)
  | p::X, w =>
    let z := scan q X (step lastBin (2*p-schedule p) w)
    (merge (point q p w) z.1,z.2)


def rigidQ : Quote := ⟨⟨⟨10,10,1⟩,⟨10,10,1⟩,5⟩,pattern 1 1 0 0,1⟩
def doubleQ : Quote := ⟨⟨⟨2,2,2⟩,⟨2,2,2⟩,1⟩,pattern 0 1 1 0,1⟩
def threeQ : Quote := ⟨⟨⟨3,3,3⟩,⟨3,3,3⟩,0⟩,pattern 0 1 1 1,1⟩
def mixQ : Quote := ⟨⟨⟨4,4,4⟩,⟨5,5,5⟩,4⟩,pattern 0 4 1 0,4⟩

end Pin

end NDCSGeneral.Q3.Thirteen
