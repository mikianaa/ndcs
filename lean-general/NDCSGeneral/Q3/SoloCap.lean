import NDCSGeneral.Q3.SoloData

namespace NDCSGeneral.Q3.DP
open Three Case4

variable {S : List Nat} {a b d p : Nat} {U : Slots} {m : Case4}

inductive Situation (U : Slots) : Case4 → Nat → Nat → Prop where
  | centered {a : Nat} (ha : Leaf a) (ne : a ≠ 5) (all : ∀ n, repeated U n → a ∣ n) :
      Situation U centre a a
  | ranked {a : Nat} (ha : Leaf a) (all : ∀ n, triple U n → a ∣ n)
      (only : ∀ p, Leaf p → p ≠ a → ¬repeated U p) (no : ¬triple U a)
      (edges : ∀ p, Leaf p → p ≠ a → ¬triple U (p*a)) : Situation U rank a a
  | paired {a b : Nat} (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b) (all : ∀ n, triple U n → a ∣ n)
      (only : ∀ p, Leaf p → p ≠ a → ¬repeated U p) (no : ¬triple U a)
      (hit : ∀ n, repeated U n → a ∣ n ∨ b ∣ n) : Situation U pair a b

def used (m : Case4) (a b p : Nat) :=
  if p=a then (if m=centre then full else less)
  else if m=pair ∧ p=b then side else m

def plan (m : Case4) (a b : Nat) (S : List Nat) :=
  units m (decide (a ∈ S)) (decide (b ∈ S)) (2^S.length)

def penalty (a b d : Nat) (S : List Nat) :=
  (2-chance a d S)*(2-chance b d S)

theorem penalty_step (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b) (hp : Leaf p)
    (np : p ∉ S) (d : Nat) :
    penalty a b d S + penalty a b (d*p) S = 2*penalty a b d (p::S) := by
  have sub : (2-chance p d S)+(2-chance p (d*p) S) = 2*(2-chance p d (p::S)) := by
    have := chance_le p d S
    have := chance_le p (d*p) S
    have := chance_self np d
    omega
  unfold penalty
  by_cases e : a=p
  · subst a
    obtain ⟨x,y⟩ := chance_other (d := d) (S := S) hb hp (Ne.symm ab)
    rw [x,y,←Nat.add_mul,sub,Nat.mul_assoc]
  obtain ⟨x,y⟩ := chance_other (d := d) (S := S) ha hp e
  rw [x,y,←Nat.mul_add,Nat.mul_left_comm 2]
  by_cases f : b=p
  · subst b; rw [sub]
  obtain ⟨u,v⟩ := chance_other (d := d) (S := S) hb hp f
  rw [u,v,Nat.two_mul]

theorem pair_capacity (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b)
    (all : ∀ n, triple U n → a ∣ n) (hit : ∀ n, repeated U n → a ∣ n ∨ b ∣ n)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) (d : Nat) :
    4*capacity (copies [1,3,6] U) S d + penalty a b d S*2^S.length ≤
      (8+2*chance a d S)*2^S.length := by
  induction S generalizing d with
  | nil =>
    have := copies_max U d
    have hp : ¬a ∣ d → copies [1,3,6] U d ≤ 2 := fun h => copies_two (fun m => h (all d m))
    have hh : ¬a ∣ d → ¬b ∣ d → copies [1,3,6] U d ≤ 1 :=
      fun x y => copies_one (fun m => y ((hit d m).resolve_left x))
    by_cases x : a ∣ d <;> by_cases y : b ∣ d <;>
      simp [capacity,penalty,chance,x,y] at * <;> omega
  | cons p S ih =>
    obtain ⟨np,ns⟩ := List.nodup_cons.mp ns
    specialize ih ns (fun r m => ps r (List.mem_cons_of_mem _ m))
    have e := penalty_step ha hb ab (ps p (by simp)) np d
    have c : chance a d S + chance a (d*p) S = 2*chance a d (p::S) := by
      by_cases h : a=p
      · subst a; exact chance_self np d
      obtain ⟨u,v⟩ := chance_other (d := d) (S := S) ha (ps p (by simp)) h
      rw [u,v,Nat.two_mul]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add (ih d) (ih (d*p))) (Nat.le_of_eq ?_))
    ·
      rw [capacity,List.length_cons,Nat.pow_succ]
      have z := congrArg (fun n => n*2^S.length) e
      grind
    rw [List.length_cons,Nat.pow_succ]
    have z := congrArg (fun n => n*2^S.length) c
    grind

theorem solo_capacity (ha : Leaf a) (all : ∀ n, triple U n → a ∣ n)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) (nd : ¬a ∣ d) :
    2*(capacity (copies [1,3,6] U) S d + debit U d) ≤
      (if a ∈ S then 5 else 4)*2^S.length := by
  have z := compulsory_capacity (D := [a]) (by simp) (by simpa using ha) (U := U)
    (by simpa using all) ns ps d
  by_cases e : a ∈ S <;> simp [chance,nd,e,odds] at z ⊢ <;> omega

theorem rank_capacity (ha : Leaf a) (all : ∀ n, triple U n → a ∣ n)
    (no : ¬repeated U p) (edge : ¬triple U (p*a)) (np : ¬a ∣ p)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) (yes : a ∈ S) :
    2*(capacity (copies [1,3,6] U) S p+2) ≤ 5*2^S.length := by
  induction S with
  | nil => contradiction
  | cons r S ih =>
    obtain ⟨nr,nd⟩ := List.nodup_cons.mp ns
    have pr := ps r (by simp)
    have tail := fun x m => ps x (List.mem_cons_of_mem r (l := S) m)
    rw [capacity,List.length_cons,Nat.pow_succ]
    rcases List.mem_cons.mp yes with e|m
    · subst r
      have z := solo_capacity ha all nd tail np
      simp [debit,no,nr] at z
      have := omit_empty U S (p*a)
      have := copies_two edge
      omega
    have z := solo_capacity ha all nd tail (miss_mul ha pr (fun e => nr (e ▸ m)) np)
    rw [if_pos m] at z
    specialize ih nd tail m
    omega

theorem plan_bound (h : Situation U m a b) (hp : Leaf p)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) :
    capacity (copies [1,3,6] U) S p ≤ plan (used m a b p) a b S := by
  have hi := omit_empty U S p
  cases h with
  | centered ha ne all =>
    by_cases e : p=a
    · simpa [plan,used,e,units] using capacity_limit (copies_max U) S p
    have z := through_count ha all ns ps (fun d : a ∣ p => e (leaf_eq ha hp d).symm)
    by_cases l : a ∈ S <;> simp [plan,used,e,units,l] at z ⊢ <;> omega
  | ranked ha all only no edges =>
    by_cases e : p=a
    · subst p
      have := copies_two no
      simp [used,plan,units]; omega
    have np : ¬a ∣ p := fun d => e (leaf_eq ha hp d).symm
    by_cases l : a ∈ S
    · have := rank_capacity ha all (only p hp e) (edges p hp e) np ns ps l
      simp [used,plan,units,e,l]; omega
    have z := solo_capacity ha all ns ps np
    simp [debit,only p hp e,l,used,plan,units,e] at z ⊢
    omega
  | paired ha hb ab all only no hit =>
    by_cases e : p=a
    · subst p
      have := copies_two no
      simp [used,plan,units]; omega
    by_cases f : p=b
    · have np : ¬a ∣ p := fun d => e (leaf_eq ha hp d).symm
      have z := solo_capacity ha all ns ps np
      by_cases l : a ∈ S <;>
        simp [debit,only b hb (Ne.symm ab),l,used,plan,units,f,Ne.symm ab] at z ⊢ <;> omega
    have z := pair_capacity ha hb ab all hit ns ps p
    by_cases l : a ∈ S <;> by_cases k : b ∈ S <;>
      simp [penalty,at_pivot ha hp (Ne.symm e),at_pivot hb hp (Ne.symm f),l,k,
        used,plan,units,e,f] at z ⊢ <;> omega

end NDCSGeneral.Q3.DP
