import NDCSGeneral.Q3.EmptyModel
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

def scanAll (B : Trials) (k : Model) : Trials → State → Nat × Nat × State
  | [], w => (0,0,w)
  | p::X, w =>
    let z := scanAll B k X (step lastBin (2*p-schedule p) w)
    let x := rankedUnit B k p w false
    let y := rankedUnit B k p w true
    (x+z.1,max (y-x) z.2.1,z.2.2)

variable {X Y B : Trials} {k : Model} {w w' u : State} {a b c d g m n l : Nat}

theorem scan_same (B : Trials) (k : Model) (X : Trials) (w : State) :
    scanCost B k X w = ((scanAll B k X w).1,(scanAll B k X w).2.1) := by
  induction X generalizing w with
  | nil => rfl
  | cons p X ih => rw [scanCost,ih,scanAll]

theorem join_all (e : scanAll B k X w = (a,b,u)) (f : scanAll B k Y u = (c,d,w')) :
    scanAll B k (X++Y) w = (a+c,max b d,w') := by
  induction X generalizing a b w with
  | nil =>
    simp [scanAll] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    simpa using f
  | cons p X ih =>
    generalize t : scanAll B k X (step lastBin (2*p-schedule p) w) = z
    obtain ⟨x,y,v⟩ := z
    rw [scanAll,t] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rw [List.cons_append,scanAll,ih t]
    simp only [Nat.add_assoc,Nat.max_assoc]

theorem extend_all (lim : m+n+l ≤ 4096)
    (e : scanAll B k (segment m n) w = (a,b,u))
    (f : scanAll B k (segment (m+n) l) u = (c,d,w')) :
    scanAll B k (segment m (n+l)) w = (a+c,max b d,w') := by
  rw [←strip_segment (by omega),strip_add,strip_segment (by omega),strip_segment (by omega)]
  exact join_all e f

def CostCheck (B : Trials) (k : Model) (m price : Nat) :=
  let z := scanCost B.reverse k (segment m (4096-m)) (start weight lastBin)
  checkCost B k z.1 z.2 price = true

theorem finish_all {price : Nat}
    (e : scanAll B.reverse k (segment m (4096-m)) (start weight lastBin) = (a,b,u))
    (f : checkCost B k a b price = true) : CostCheck B k m price := by
  unfold CostCheck; rw [scan_same,e]; exact f

end NDCSGeneral.Q3.Twelve
