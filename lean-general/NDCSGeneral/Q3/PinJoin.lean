import NDCSGeneral.Q3.PinCost

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000

namespace Pin
open DP Sieve Three Cells
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {q : Quote} {X Y : Trials} {w u v : State} {a b : Bill} {m n l : Nat}

theorem merge_assoc (a b c : Bill) : merge (merge a b) c = merge a (merge b c) := by
  simp [merge,Nat.add_assoc,Nat.max_assoc]

theorem scan_add (x : scan q X w = (a,u)) (y : scan q Y u = (b,v)) :
    scan q (X++Y) w = (merge a b,v) := by
  induction X generalizing w a with
  | nil =>
    simp [scan] at x
    obtain ⟨rfl,rfl⟩ := x
    simpa [merge] using y
  | cons p X ih =>
    generalize e : scan q X (step lastBin (2*p-schedule p) w) = z
    obtain ⟨c,t⟩ := z
    rw [scan,e] at x
    simp only [Prod.mk.injEq] at x
    obtain ⟨rfl,rfl⟩ := x
    rw [List.cons_append,scan,ih e,merge_assoc]

theorem expand (lim : m+n+l ≤ 262144)
    (x : scan q (segment m n) w = (a,u))
    (y : scan q (segment (m+n) l) u = (b,v)) :
    scan q (segment m (n+l)) w = (merge a b,v) := by
  rw [←strip_segment (by omega),strip_add,strip_segment (by omega),strip_segment (by omega)]
  exact scan_add x y

def Checked (q : Quote) (a : Bill) :=
  ∃ w, scan q (segment 13 16371) (start weight lastBin) = (a,w)


end Pin

end NDCSGeneral.Q3.Thirteen
