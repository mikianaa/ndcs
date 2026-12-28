import NDCSGeneral.Q3.Missing
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def withMarks (a b c d e f : Bool) :=
  (if a then [5] else []) ++ (if b then [11] else []) ++
  (if c then [13] else []) ++ (if d then [17] else []) ++
  (if e then [19] else []) ++ (if f then [23] else [])

def frontMarks (M : Trials) := withMarks (decide (5 ∈ M)) (decide (11 ∈ M))
  (decide (13 ∈ M)) (decide (17 ∈ M)) (decide (19 ∈ M)) (decide (23 ∈ M))

theorem front_mem {p : Nat} {M : Trials} : p ∈ frontMarks M ↔ p ∈ earlyPrimes ∧ p ∈ M := by
  have t (x : Nat) : p ∈ (if decide (x ∈ M) then [x] else []) ↔ p = x ∧ x ∈ M := by
    by_cases e : x ∈ M <;> simp [e]
  simp only [frontMarks,withMarks,List.mem_append,t,earlyPrimes,List.mem_cons,List.not_mem_nil]
  grind

theorem front_rate (M L : Trials) (h : ∀ p ∈ L, p ∈ earlyPrimes)
    (closed : Bool) (c l : Nat) :
    rateTree M closed L c l = rateTree (frontMarks M) closed L c l := by
  induction L generalizing c l with
  | nil => rfl
  | cons p L ih =>
    have e (j : Nat) : cut M p j = cut (frontMarks M) p j := by
      simp only [cut,front_mem,h p (by simp),true_and]
    specialize ih (fun _ k => h _ (List.mem_cons_of_mem _ k))
    rw [rateTree,rateTree,e,ih,ih]

def estimate (M : Trials) (b : Bool) :=
  3*rateTree [] false earlyPrimes 1 0 + rateTree M b earlyPrimes 5 1

def weak (M : Trials) := M.length ≤ 1 ∨ (M.length ≤ 2 ∧ 5 ∉ M)

instance (M : Trials) : Decidable (weak M) := by unfold weak; infer_instance

set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
theorem tests : ∀ a b c d e f : Bool,
    let M := withMarks a b c d e f
    (weak M → estimate M false < 4000) ∧
    (M.length ≤ 3 → estimate M true < 4000) := by decide +kernel

theorem pass_marks (M : Trials) :
    (weak (frontMarks M) → estimate (frontMarks M) false < 4000) ∧
    ((frontMarks M).length ≤ 3 → estimate (frontMarks M) true < 4000) := tests .. 

end NDCSGeneral.Q3.Eleven
