import NDCSGeneral.Q3.Auction

namespace NDCSGeneral.Q3.DP
open Three

variable {P D S : List Nat} {a b p q d : Nat} {U : Slots}

def odds (d : Nat) (S : List Nat) : List Nat → Nat
  | [] => 1
  | a::D => chance a d S * odds d S D

theorem odds_other (pr : ∀ a ∈ D, Leaf a) (hp : Leaf p) (np : p ∉ D) (d : Nat) (S : List Nat) :
    odds d (p::S) D = odds d S D ∧ odds (d*p) S D = odds d S D := by
  induction D with
  | nil => exact ⟨rfl,rfl⟩
  | cons a D ih =>
    simp only [List.mem_cons,not_or] at np
    obtain ⟨x,y⟩ := chance_other (d := d) (S := S) (pr a (by simp)) hp (Ne.symm np.1)
    obtain ⟨u,v⟩ := ih (fun r h => pr r (List.mem_cons_of_mem _ h)) np.2
    simp only [odds,x,y,u,v,and_self]

theorem odds_step (nd : D.Nodup) (pr : ∀ a ∈ D, Leaf a) (hp : Leaf p) (np : p ∉ S) (d : Nat) :
    odds d S D + odds (d*p) S D = 2 * odds d (p::S) D := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have rest := fun r h => pr r (List.mem_cons_of_mem a (l := D) h)
    by_cases e : a=p
    · subst a
      obtain ⟨x,y⟩ := odds_other rest hp na d S
      rw [odds,odds,odds,x,y,←Nat.add_mul,chance_self np, Nat.mul_assoc]
    obtain ⟨x,y⟩ := chance_other (d := d) (S := S) (pr a (by simp)) hp e
    rw [odds,odds,odds,x,y,←Nat.mul_add,ih nd rest,Nat.mul_left_comm]

theorem odds_all (h : ∀ a ∈ D, a ∣ d) : odds d S D = 2^D.length := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    rw [odds,ih (fun r m => h r (List.mem_cons_of_mem _ m)),List.length_cons,Nat.pow_succ,
      Nat.mul_comm,chance,if_pos (h a (by simp))]

open Classical in
noncomputable def debit (U : Slots) (d : Nat) := if repeated U d then 0 else 1

theorem compulsory_capacity (nd : D.Nodup) (pr : ∀ a ∈ D, Leaf a)
    (rule : ∀ n, triple U n → ∀ a ∈ D, a ∣ n)
    (ns : S.Nodup) (ps : ∀ p ∈ S, Leaf p) (d : Nat) :
    2^D.length * (capacity (copies [1,3,6] U) S d + debit U d) ≤
      2^D.length * (2*2^S.length) + odds d S D * 2^S.length := by
  induction S generalizing d with
  | nil =>
    simp only [capacity,List.length_nil,Nat.pow_zero,Nat.mul_one]
    by_cases h : triple U d
    · rw [odds_all (rule d h),debit,if_pos h.repeat,Nat.add_zero]
      have := Nat.mul_le_mul_left (2^D.length) (copies_max U d)
      omega
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.mul_le_mul_left
    unfold debit
    split
    · exact copies_two h
    rename_i hn
    have := copies_one hn
    omega
  | cons p S ih =>
    obtain ⟨np,ns⟩ := List.nodup_cons.mp ns
    specialize ih ns (fun r e => ps r (List.mem_cons_of_mem _ e))
    have a := ih d
    have b := ih (d*p)
    rw [capacity,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^S.length),
      ←Nat.mul_assoc (odds ..),Nat.mul_comm (odds ..) 2,← odds_step nd pr (ps p (by simp)) np d,
      Nat.add_mul]
    rw [Nat.mul_add] at a b
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc 2,show 2*2=2+2 by decide,Nat.add_mul,Nat.mul_add]
    omega

structure Required (U : Slots) (t : Bool) (a b q : Nat) : Prop where
  ha : Leaf a
  hq : Leaf q
  aq : a < q
  first : ∀ n, triple U n → a ∣ n
  top : ∀ n, triple U n → q ∣ n
  middle : t = true → Leaf b ∧ a ≠ b ∧ b < q ∧ ∀ n, triple U n → b ∣ n
  only : t = false → ∀ r, Leaf r → repeated U r → r = a ∨ r = q

def capAt (U : Slots) (p : Nat) (S : List Nat) (m r : Nat) (D : List Nat) :=
  capacity (copies [1,3,6] U) S p ≤ 2*2^S.length-m + gate D (fun j => 2^j/r) S

def fitsAt (U : Slots) (t : Bool) (a b q p : Nat) (S : List Nat) :=
  if p=q then
    if t then capAt U p S 0 4 [a,b] else capAt U p S 0 2 [a]
  else if p=a then
    if t then capAt U p S 0 8 [a,b] else capAt U p S 0 0 [a,q]
  else if t then capAt U p S 0 8 [a,b] else capAt U p S 1 4 [a,q]

theorem at_pivot (h : Leaf a) (hp : Leaf p) (e : a ≠ p) (S : List Nat) :
    chance a p S = if a ∈ S then 1 else 0 := by
  rw [chance,if_neg (fun d => e (leaf_eq h hp d))]

theorem required_fit {t : Bool} (h : Required U t a b q) (hp : Leaf p)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) (ord : ∀ r ∈ S, r < p) :
    fitsAt U t a b q p S := by
  have aq := h.aq
  have upper (lt : p < q) : capacity (copies [1,3,6] U) S p ≤ 2*2^S.length := by
    have no : q ∉ S := fun m => Nat.not_lt_of_ge (Nat.le_of_lt lt) (ord q m)
    have e := compulsory_capacity (D := [q]) (by simp) (by simpa using h.hq)
      (U := U) (by simpa using h.top) ns ps p
    simp [odds,at_pivot h.hq hp (by omega : q ≠ p),no] at e
    omega
  unfold fitsAt
  by_cases eq : p=q
  · subst p
    rw [if_pos rfl]
    cases t with
    | false =>
      have e := compulsory_capacity (D := [a]) (by simp) (by simpa using h.ha)
        (U := U) (by simpa using h.first) ns ps q
      by_cases m : a ∈ S <;>
        simp [odds,at_pivot h.ha hp (by omega : a ≠ q),m,capAt,gate] at e ⊢ <;> omega
    | true =>
      obtain ⟨hb,ab,bq,mb⟩ := h.middle rfl
      have e := compulsory_capacity (D := [a,b]) (by simp [ab]) (by simp [h.ha,hb])
        (U := U) (by intro n hn; simp [h.first n hn,mb n hn]) ns ps q
      by_cases m : a ∈ S <;> by_cases l : b ∈ S <;>
        simp [odds,at_pivot h.ha hp (by omega : a ≠ q),at_pivot hb hp (by omega : b ≠ q),
          m,l,capAt,gate,List.cons_subset] at e ⊢ <;> omega
  rw [if_neg eq]
  by_cases ep : p=a
  · subst p
    cases t <;> simp only [if_true,Bool.false_eq_true,if_false,capAt,Nat.sub_zero] <;>
      exact Nat.le_trans (upper aq) (Nat.le_add_right ..)
  rw [if_neg ep]
  cases t with
  | false =>
    have no : ¬repeated U p := fun m => eq ((h.only rfl p hp m).resolve_left ep)
    have e := compulsory_capacity (D := [a,q]) (by simp [Nat.ne_of_lt aq])
      (by simp [h.ha,h.hq]) (U := U) (by intro n hn; simp [h.first n hn,h.top n hn]) ns ps p
    by_cases m : a ∈ S <;> by_cases l : q ∈ S <;>
      simp [odds,at_pivot h.ha hp (Ne.symm ep),at_pivot h.hq hp (Ne.symm eq),
        m,l,capAt,gate,List.cons_subset,debit,no] at e ⊢ <;> omega
  | true =>
    obtain ⟨hb,ab,bq,mb⟩ := h.middle rfl
    by_cases eb : p=b
    · subst p
      exact Nat.le_trans (upper bq) (Nat.le_add_right ..)
    have e := compulsory_capacity (D := [a,b,q]) (by simp [ab,Nat.ne_of_lt aq,Nat.ne_of_lt bq])
      (by simp [h.ha,hb,h.hq]) (U := U)
      (by intro n hn; simp [h.first n hn,mb n hn,h.top n hn]) ns ps p
    by_cases m : a ∈ S <;> by_cases l : b ∈ S <;> by_cases i : q ∈ S <;>
      simp [odds,at_pivot h.ha hp (Ne.symm ep),at_pivot hb hp (Ne.symm eb),
        at_pivot h.hq hp (Ne.symm eq),m,l,i,capAt,gate,List.cons_subset] at e ⊢ <;> omega

end NDCSGeneral.Q3.DP
