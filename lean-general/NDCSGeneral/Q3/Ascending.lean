import NDCSGeneral.Q3.Panel
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def label (i : Vec) := 1000*i.a + 100*i.b + 10*i.c + i.d
def keyCode (q : Vec × Vec) := 10000*label q.1 + label q.2

def rising : Nat → List (Vec × Vec) → Bool
  | _,[] => true
  | i,q::L => decide (i < keyCode q) && rising (keyCode q) L

theorem rising_ok {L : List (Vec × Vec)} {i : Nat} (h : rising i L) :
    L.Nodup ∧ ∀ x ∈ L, i < keyCode x := by
  induction L generalizing i with
  | nil => simp
  | cons x L ih =>
    simp only [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨nd,e⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (e _ m),nd⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact h.1
    exact Nat.lt_trans h.1 (e _ m)

theorem ascend {r u : Vec} {L : List Root}
    (h : L.map Root.key = domain r u) (t : rising 0 (L.map Root.key)) :
    aligned r u L := ⟨h,(rising_ok t).1⟩

end NDCSGeneral.Q3.Eleven
