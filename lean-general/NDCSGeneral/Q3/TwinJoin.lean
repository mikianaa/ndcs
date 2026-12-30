import NDCSGeneral.Q3.TwinProof

namespace NDCSGeneral.Q3.Three
open DP

def Both (X : List Nat) (s t : State) (u v : Nat) :=
  run four (ceiling5 3 6 38 62 four) lastBin 14400 X s = (u,t) ∧
  run four (ceiling5 4 5 46 54 four) lastBin 16000 X s = (v,t)

theorem both_twins (X : List Nat) (s : State) :
    Both X s (twins X s).2.2 (twins X s).1 (twins X s).2.1 := by
  induction X generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p X ih =>
    obtain ⟨a,b⟩ := ih (step lastBin (2*p-four p) s)
    rw [Both,run,run,a,b,twins,funext (peak36 p),funext (peak45 p)]
    exact ⟨rfl,rfl⟩

def Accum (n : Nat) (t : State) (u v : Nat) :=
  Both (strip 7 n) (start weight lastBin) t u v

theorem twin_initial : Accum 0 (start weight lastBin) 0 0 := ⟨rfl,rfl⟩

theorem twin_more {n : Nat} (m : Nat) {t r : State} {u v a b : Nat} (lim : 7+n+m ≤ 262144)
    (prev : Accum n t u v) (part : twins (segment (7+n) m) t = (a,b,r)) :
    Accum (n+m) r (u+a) (v+b) := by
  have h := both_twins (segment (7+n) m) t
  rw [part] at h
  obtain ⟨hu,hv⟩ := h
  obtain ⟨pu,pv⟩ := prev
  unfold Accum Both
  rw [strip_add,strip_segment lim,run_join,run_join,pu,pv]
  dsimp only
  rw [hu,hv]
  exact ⟨rfl,rfl⟩

end NDCSGeneral.Q3.Three
