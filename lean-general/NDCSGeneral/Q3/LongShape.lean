import NDCSGeneral.Q3.LongDP

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells

def needed (hit : Bool) := if hit then 1 else 2
def bonusN (high hit : Bool) (j i : Nat) :=
  if high then enough j 4 else
    if i+needed hit ≤ j then 2^(j-needed hit) else 0
def amount (high hit : Bool) (p j i : Nat) :=
  cost (plan p) (2^j) (bonusN high hit j i) (if hit then 0 else 2)
def charge (high hit : Bool) (D : List Nat) (p : Nat) (S : List Nat) :=
  amount high hit p S.length (freeN D S)
noncomputable def billRow (s : Family) (b z : Int) (p : Nat) (S : List Nat) :=
  let n := 2^S.length+capacity (more s b z) S p
  2*(2*n-plan p)+(2*(n+capacity (pool s z) S p)-plan p)

structure Restricted (s : Family) (b z : Int) (high : Bool) (D : List Nat) : Prop where
  all : ∀ i, Point s b z i → i ∈ D
  size : D.length = if high then 1 else 2
  large : high = true → ¬ Short s b z 4
  pair : high = false → D.Nodup ∧ (∀ q ∈ D, Leaf q) ∧ Needs s b z D

variable {s : Family} {b z : Int} {high : Bool} {D E S : List Nat} {p : Nat}

theorem free_count (nd : E.Nodup) (sub : E ⊆ S) (inc : E ⊆ D) :
    freeN D S + E.length ≤ S.length := by
  have l : E ⊆ S.filter (fun x => decide (x ∈ D)) :=
    fun i m => List.mem_filter.mpr ⟨sub m,decide_eq_true (inc m)⟩
  have t := slot_length nd l
  have f : freeN D S+(S.filter (fun x => decide (x ∈ D))).length = S.length := by
    clear sub l t
    induction S with
    | nil => rfl
    | cons i S ih =>
      rw [free_cons]
      by_cases h : i ∈ D <;> simp [h] <;> omega
  omega

theorem compulsory (nd : E.Nodup) (pr : ∀ q ∈ E, Leaf q) (req : Needs s b z E)
    (inc : E ⊆ D) (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (hp : Leaf p) (np : p ∉ E) :
    capacity (more s b z) S p ≤
      if freeN D S+E.length ≤ S.length then 2^(S.length-E.length) else 0 := by
  have h := needs_cap nd pr req ns ps p
  rw [odds_gate hp np pr] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:Nat)^E.length from Nat.pow_pos (by decide))
  apply Nat.le_trans h
  by_cases a : E ⊆ S
  · have le := free_count nd a inc
    rw [if_pos a,if_pos le,Nat.one_mul,←Nat.pow_add,Nat.add_sub_of_le (by omega)]; exact Nat.le_refl _
  rw [if_neg a,Nat.zero_mul]; exact Nat.zero_le _

theorem rule_extra (r : Restricted s b z high D)
    (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (hp : Leaf p) :
    capacity (more s b z) S p ≤ bonusN high (decide (p ∈ D)) S.length (freeN D S) := by
  cases high with
  | true => exact more_bound (r.large rfl) hp S ps
  | false =>
    obtain ⟨nd,pr,req⟩ := r.pair rfl
    have l : D.length=2 := r.size
    by_cases m : p ∈ D
    · have a : D.erase p ⊆ D := fun i h => List.mem_of_mem_erase h
      have e := compulsory (nd.erase p) (fun i h => pr i (a h))
        (fun n u i h => req n u i (a h)) a ns ps hp nd.not_mem_erase
      rw [List.length_erase_of_mem m,l] at e
      rw [decide_eq_true m]; exact e
    have e := compulsory nd pr req (List.Subset.refl D) ns ps hp m
    rw [l] at e
    rw [decide_eq_false m]; exact e

theorem rule_bound (r : Restricted s b z high D)
    (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (hp : Usable p) :
    billRow s b z p S ≤ charge high (decide (p ∈ D)) D p S := by
  have x := rule_extra r ns ps hp.1
  have y := capacity_limit (pool_lim s z) S p
  simp only [billRow,charge,amount,cost]
  by_cases m : p ∈ D
  · rw [decide_eq_true m] at x ⊢
    simp only [if_true]; omega
  have a := omit_pivot (f := anyPoint s z) (p := p) (by intro n; unfold anyPoint; split <;> decide)
    (if_pos (pool_off hp (fun v => m (r.all p v)))) S
  have := pool_count s z S p
  rw [decide_eq_false m] at x ⊢
  simp only [Bool.false_eq_true,if_false]; omega

theorem anti {i l : Nat} (h : i ≤ l) (high hit : Bool) (p j : Nat) :
    amount high hit p j l ≤ amount high hit p j i := by
  have e : bonusN high hit j l ≤ bonusN high hit j i := by
    unfold bonusN; split
    · exact Nat.le_refl _
    split
    · rw [if_pos (by omega)]; exact Nat.le_refl _
    exact Nat.zero_le _
  simp only [amount,cost]; omega

end NDCSGeneral.Q3.Wide
