import NDCSGeneral.Q3.AfterPeak
import NDCSGeneral.Q3.AfterSaving
import NDCSGeneral.Q3.AfterJoin

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Pure Tail

/-- Coefficients of a*x-law plus b*doubled-law under a single selection. -/
def combine (a b : Vec) (g : Nat → Nat) : Fees :=
  fun e x => e a*g x + e b*g (2*x)

def lookup (r u l a b X : Vec) (k : Nat) :=
  fourMax r u l X (combine a b (knot k))

structure Ticket where
  U : List Nat
  C : Curve
  Q : After.Book
  cut : Nat
  Z : Nat

def check (r u l a b : Vec) (t : Ticket) :=
  decide (t.U.length = 40) && t.U.all (fun z => decide (z ≤ read t.U 0)) &&
  t.C.all (fun z => decide (z.1 ≤ 40)) &&
  ((List.range 40).all fun k => decide (curve t.C (knot k) = read t.U k)) &&
  ((options false).all fun x => decide ((t.Q x).length = 40) &&
    (List.range 40).all fun k =>
      decide (lookup r u l a b x k ≤ read (t.Q x) k) && decide (read (t.Q x) k ≤ read t.U k)) &&
  decide (t.cut ≤ 262131) &&
  decide (weight * value meter128.bins t.U + rate 0 * moment3 t.C * meter128.st.cube <
    weight * (weight * t.Z + collect t.U t.Q (segment 13 t.cut) []))

def ordinary (w b : Vec) : Vec :=
  ⟨w.a*(120-b.a),w.b*(120-b.b),w.c*(120-b.c),w.d*(120-b.d)⟩
def doubleW (w : Vec) := many 5 w
def zeroW : Vec := ⟨0,0,0,0⟩

def test (r u l w b : Vec) (V X : List Vec) (s t : Ticket) (Z : Nat) :=
  decide (b.a ≤ 120 ∧ b.b ≤ 120 ∧ b.c ≤ 120 ∧ b.d ≤ 120) &&
  V.all (fun v => decide (l.a ≤ v.a ∧ l.b ≤ v.b ∧ l.c ≤ v.c ∧ l.d ≤ v.d ∧
    Z ≤ target r u v (weightAt (Twenty.triple w) (sched13 b) [13]))) &&
  X.all (fun x => decide (fourMax r u l x (fee13 w b) + s.Z + t.Z ≤ Z)) &&
  check r u l (ordinary w b) (doubleW w) s &&
  check r u l zeroW (doubleW w) t

end NDCSGeneral.Q3.After
