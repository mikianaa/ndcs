import NDCSGeneral.Q3.LastCharge

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

structure Scheme where
  pair : Nat
  triple : Nat
  more : Nat

def countAt (k : Scheme) (j d w : Nat) :=
  if k.pair ≤ w then enough j (1-d)
  else if k.triple ≤ w then enough j (2-d)
  else if k.more ≤ w then enough j (3-d)
  else 0

def tally (k : Scheme) (j : Nat) : Trials → Nat → Nat → Nat
  | [], d, w => countAt k j d w
  | a::L, d, w => tally k j L d w + tally k j L (d+1) (w+a)

def amount (k : Scheme) (t j y : Nat) (L : Trials) :=
  2*(2^(j+L.length) + 3*tally k j L 0 y)-t

def price (k : Scheme) (f : Nat → Nat) (p : Nat) (S : Trials) :=
  amount k (schedule p) 0 (f p) (S.map f)

def head4 : Trials := [5,7,11,13]

def pattern (a b c d i : Nat) :=
  if i=5 then a else if i=7 then b else if i=11 then c else if i=13 then d else 0

structure Quote where
  k : Scheme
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

def highQ : Quote := ⟨⟨10,10,0⟩,pattern 0 0 0 0,0⟩
def tripleQ : Quote := ⟨⟨10,1,1⟩,pattern 1 1 1 0,1⟩
def pairQ : Quote := ⟨⟨2,1,1⟩,pattern 1 1 0 0,1⟩
def forkQ : Quote := ⟨⟨5,2,2⟩,pattern 4 1 1 0,4⟩
def triangleQ : Quote := ⟨⟨2,2,2⟩,pattern 1 1 1 0,1⟩
def starQ : Quote := ⟨⟨4,3,3⟩,pattern 4 1 1 1,4⟩
def sevenQ : Quote := ⟨⟨1,1,1⟩,pattern 0 1 0 0,0⟩
def largeQ : Quote := ⟨⟨1,1,1⟩,pattern 0 0 1 0,1⟩
def bothQ : Quote := ⟨⟨2,2,2⟩,pattern 1 4 1 0,0⟩
def otherQ : Quote := ⟨⟨2,2,2⟩,pattern 1 4 0 1,0⟩

end NDCSGeneral.Q3.Thirteen
