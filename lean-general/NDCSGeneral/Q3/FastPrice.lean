import NDCSGeneral.Q3.LawArray

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def four (a b c d : Vec) := six zeroW zeroW a b c d
def snap (f : Nat → Nat) (x : Nat) := (if x < 11 then (if x < 6 then (if x < 3 then (if x < 2 then (if x = 1 then f 1 else f x) else (if x = 2 then f 2 else f x)) else (if x < 4 then (if x = 3 then f 3 else f x) else (if x < 5 then (if x = 4 then f 4 else f x) else (if x = 5 then f 5 else f x)))) else (if x < 8 then (if x < 7 then (if x = 6 then f 6 else f x) else (if x = 7 then f 7 else f x)) else (if x < 9 then (if x = 8 then f 8 else f x) else (if x < 10 then (if x = 9 then f 9 else f x) else (if x = 10 then f 10 else f x))))) else (if x < 16 then (if x < 13 then (if x < 12 then (if x = 11 then f 11 else f x) else (if x = 12 then f 12 else f x)) else (if x < 14 then (if x = 13 then f 13 else f x) else (if x < 15 then (if x = 14 then f 14 else f x) else (if x = 15 then f 15 else f x)))) else (if x < 18 then (if x < 17 then (if x = 16 then f 16 else f x) else (if x = 17 then f 17 else f x)) else (if x < 19 then (if x = 18 then f 18 else f x) else (if x < 20 then (if x = 19 then f 19 else f x) else (if x = 20 then f 20 else f x))))))
def table (x : Nat) := (if x < 36 then (if x < 12 then (if x < 5 then (if x < 3 then (if x < 2 then (if x = 1 then lane1 else columns x) else (if x = 2 then lane2 else columns x)) else (if x < 4 then (if x = 3 then lane3 else columns x) else (if x = 4 then lane4 else columns x))) else (if x < 8 then (if x < 6 then (if x = 5 then lane5 else columns x) else (if x = 6 then lane6 else columns x)) else (if x < 10 then (if x = 8 then lane8 else columns x) else (if x = 10 then lane10 else columns x)))) else (if x < 20 then (if x < 16 then (if x < 14 then (if x = 12 then lane12 else columns x) else (if x = 14 then lane14 else columns x)) else (if x < 18 then (if x = 16 then lane16 else columns x) else (if x = 18 then lane18 else columns x))) else (if x < 28 then (if x < 24 then (if x = 20 then lane20 else columns x) else (if x = 24 then lane24 else columns x)) else (if x < 32 then (if x = 28 then lane28 else columns x) else (if x = 32 then lane32 else columns x))))) else (if x < 112 then (if x < 64 then (if x < 48 then (if x < 40 then (if x = 36 then lane36 else columns x) else (if x = 40 then lane40 else columns x)) else (if x < 56 then (if x = 48 then lane48 else columns x) else (if x = 56 then lane56 else columns x))) else (if x < 80 then (if x < 72 then (if x = 64 then lane64 else columns x) else (if x = 72 then lane72 else columns x)) else (if x < 96 then (if x = 80 then lane80 else columns x) else (if x = 96 then lane96 else columns x)))) else (if x < 192 then (if x < 144 then (if x < 128 then (if x = 112 then lane112 else columns x) else (if x = 128 then lane128 else columns x)) else (if x < 160 then (if x = 144 then lane144 else columns x) else (if x = 160 then lane160 else columns x))) else (if x < 256 then (if x < 224 then (if x = 192 then lane192 else columns x) else (if x = 224 then lane224 else columns x)) else (if x < 288 then (if x = 256 then lane256 else columns x) else (if x < 320 then (if x = 288 then lane288 else columns x) else (if x = 320 then lane320 else columns x)))))))
theorem snap_eq (f : ShapeFn) : snap f = f := by
  funext x
  unfold snap
  repeat' first | rfl | split
  all_goals subst x; rfl

theorem table_eq : table = packed := by
  funext x
  unfold table
  rw [columns_eq]
  simp only [←column1,←column2,←column3,←column4,←column5,←column6,←column8,←column10,←column12,←column14,←column16,←column18,←column20,←column24,←column28,←column32,←column36,←column40,←column48,←column56,←column64,←column72,←column80,←column96,←column112,←column128,←column144,←column160,←column192,←column224,←column256,←column288,←column320]
  repeat' split
  all_goals first | subst x; rfl | rfl

def fee (w : Vec) (τ : Schedules) (T R : Trials) (g : ShapeFn) (e : Coord) := snap fun x =>
  e w * (5^T.length * skipLaw (τ e) R (fun i => g (2^(T.length+i)*x)))
def fast (f : Nat → Nat) (x : Nat) :=
  if x = 1 then f 1 else if x = 3 then f 3 else if x = 5 then f 5 else f x
def at4 (f : Nat → Nat → Nat → Nat → Nat) (x y z t : Nat) :=
  fast (fun d => fast (fun c => fast (fun b => fast (fun a => f a b c d) x) y) z) t
def charge (r u v : Vec) (f : Fees) (X Y Z S : Vec) :=
  let F := fun e : Coord => at4 (Pure.bill (e r) (11-e u) (e v) (f e)) (e X) (e Y) (e Z) (e S)
  F Vec.a + F Vec.b + (F Vec.c + F Vec.d)

theorem fast_eq (f : ShapeFn) : fast f = f := by
  funext x; unfold fast; repeat' split
  all_goals first | subst x; rfl | rfl

theorem at4_eq (f : Nat → Nat → Nat → Nat → Nat) : at4 f = f := by
  funext x y z t; simp only [at4,fast_eq]

theorem charge_eq (r u v w : Vec) (τ : Schedules) (T R : Trials) (g : ShapeFn) (X Y Z S : Vec) :
    charge r u v (fee w τ T R g) X Y Z S = contribution r u v w τ T R g X Y Z S := by
  simp only [charge,fee,at4_eq,snap_eq,contribution,vs,Pure.bill,Pure.pool,skip_add,skip_mul,
    Nat.mul_add]
  ac_rfl

def test (r u v w : Vec) (B : Choice) (T R : Trials) (U : Nat) : Bool :=
  (options false).all fun X => (options false).all fun Y =>
  (options false).all fun Z => (options false).all fun S =>
    marked 707 (U - charge r u v (fee w (schedule B) T R table) X Y Z S)

end NDCSGeneral.Q3.Eleven
