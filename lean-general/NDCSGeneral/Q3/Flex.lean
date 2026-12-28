import NDCSGeneral.Q3.Bridge

namespace NDCSGeneral.Q3.DP
open Sieve

def regular (p j : Nat) :=
  2*(if j=0 then 1 else if j≤2 then 2*2^j else 9*2^j/4) - sched p

def heavy (p j : Nat) := 2*(3*2^j-2) - sched p

def alt (q p : Nat) := if p=q then heavy p else regular p

/-- Normal cost, worst single extra cost, outgoing state. -/
def flex : List Nat → State → Nat × Nat × State
  | [], s => (0,0,s)
  | p::X, s =>
    let d := 2*p-sched p
    let f := fee lastBin 3 d (regular p) s
    let g := fee lastBin 3 d (heavy p) s
    let t := flex X (step lastBin d s)
    (f+t.1, max (g-f) t.2.1, t.2.2)

theorem alt_bound (q : Nat) {X : List Nat} (nd : X.Nodup) (s : State) :
    let a := run sched (alt q) lastBin 3 X s
    let r := flex X s
    a.2 = r.2.2 ∧ a.1 ≤ r.1 + (if q ∈ X then r.2.1 else 0) := by
  induction X generalizing s with
  | nil => simp [run,flex]
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    specialize ih nd (step lastBin (2*p-sched p) s)
    dsimp only at ih
    simp only [run,flex,ih.1,true_and,List.mem_cons]
    by_cases h : p=q
    · subst p
      simp only [alt,if_true,np,if_false,true_or] at ih ⊢
      omega
    simp only [alt,if_neg h,Ne.symm h,false_or]
    by_cases e : q ∈ X <;> simp only [e,↓reduceIte] at ih ⊢ <;> omega

def earlyCost : Nat := 873947741589312523793584560909286370
def earlyExtra : Nat := 27992001488095238095238095238095242

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem early_checked :
    flex (segment 0 4096) s0 = (earlyCost,earlyExtra,s1) := by decide +kernel

end NDCSGeneral.Q3.DP
