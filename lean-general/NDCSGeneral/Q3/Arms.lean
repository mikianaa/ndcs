import NDCSGeneral.Q3.Flex

namespace NDCSGeneral.Q3.DP
open Three

variable {U : Slots} {p q a b r d : Nat} {S : List Nat}

/-- Fraction of subsets containing r, in half units. -/
def chance (r d : Nat) (S : List Nat) :=
  if r ∣ d then 2 else if r ∈ S then 1 else 0

theorem chance_le (r d : Nat) (S : List Nat) : chance r d S ≤ 2 := by
  unfold chance
  split <;> (try split) <;> decide

theorem chance_other (hr : Leaf r) (hp : Leaf p) (ne : r ≠ p) :
    chance r d (p::S) = chance r d S ∧ chance r (d*p) S = chance r d S := by
  have eq : r ∣ d*p ↔ r ∣ d := by
    refine ⟨fun h => ?_,fun h => Nat.dvd_trans h (Nat.dvd_mul_right ..)⟩
    rw [Nat.mul_comm] at h
    exact cancel_fac (Atom.coprime ⟨hr.ordinary.1,hr.2⟩
      (fun dv => ne (leaf_eq hr hp dv))) h
  simp [chance,ne,eq]

theorem chance_self (np : p ∉ S) (d : Nat) :
    chance p d S + chance p (d*p) S = 2*chance p d (p::S) := by
  by_cases h : p ∣ d <;> simp [chance,np,h,Nat.dvd_mul_left p d]

/-- Eight times the fraction missing the centre and missing at least one leaf. -/
def missing (q a b d : Nat) (S : List Nat) :=
  (2-chance q d S)*(4-chance a d S*chance b d S)

theorem missing_step (hq : Leaf q) (ha : Leaf a) (hb : Leaf b)
    (qa : q ≠ a) (qb : q ≠ b) (ab : a ≠ b) (hp : Leaf p) (np : p ∉ S) (d : Nat) :
    missing q a b d S + missing q a b (d*p) S = 2*missing q a b d (p::S) := by
  have comp (x y z w : Nat) (h : x+y = 2*z) (hx : x ≤ 2) (hy : y ≤ 2)
      (hz : z ≤ 2) (hw : w ≤ 2) :
      (4-x*w)+(4-y*w)=2*(4-z*w) := by
    have := Nat.mul_le_mul hx hw
    have := Nat.mul_le_mul hy hw
    have := Nat.mul_le_mul hz hw
    have e := congrArg (fun u => u*w) h
    simp only [Nat.add_mul,Nat.mul_assoc] at e
    omega
  have self := chance_self np d
  unfold missing
  by_cases e : q=p
  · subst p
    obtain ⟨x,y⟩ := chance_other (S := S) (d := d) ha hq (Ne.symm qa)
    obtain ⟨u,v⟩ := chance_other (S := S) (d := d) hb hq (Ne.symm qb)
    rw [x,y,u,v,←Nat.add_mul,←Nat.mul_assoc]
    have := chance_le q d S
    have := chance_le q (d*q) S
    have := chance_le q d (q::S)
    congr 1
    omega
  obtain ⟨x,y⟩ := chance_other (S := S) (d := d) hq hp e
  rw [x,y,←Nat.mul_add,Nat.mul_left_comm 2]
  by_cases f : a=p
  · subst p
    obtain ⟨u,v⟩ := chance_other (S := S) (d := d) hb ha (Ne.symm ab)
    rw [u,v,comp _ _ _ _ self (chance_le ..) (chance_le ..) (chance_le ..) (chance_le ..)]
  obtain ⟨u,v⟩ := chance_other (S := S) (d := d) ha hp f
  rw [u,v]
  by_cases g : b=p
  · subst p
    rw [Nat.mul_comm (chance a d S), Nat.mul_comm (chance a d S), Nat.mul_comm (chance a d S),
      comp _ _ _ _ self (chance_le ..) (chance_le ..) (chance_le ..) (chance_le ..)]
  obtain ⟨j,k⟩ := chance_other (S := S) (d := d) hb hp g
  rw [j,k,Nat.two_mul]

theorem arm_capacity (hq : Leaf q) (ha : Leaf a) (hb : Leaf b)
    (qa : q ≠ a) (qb : q ≠ b) (ab : a ≠ b)
    (rule : ∀ n, repeated U n → q ∣ n ∨ (a ∣ n ∧ b ∣ n))
    (nd : S.Nodup) (pr : ∀ p ∈ S, Leaf p) (d : Nat) :
    4*capacity (copies [1,3,6] U) S d + missing q a b d S*2^S.length ≤ 12*2^S.length := by
  induction S generalizing d with
  | nil =>
    have single : ¬repeated U d → copies [1,3,6] U d ≤ 1 := copies_one
    have := copies_max U d
    specialize rule d
    simp only [capacity,List.length_nil,Nat.pow_zero,Nat.mul_one]
    by_cases h : repeated U d
    · rcases rule h with e|⟨e,f⟩ <;> simp [missing,chance, *] <;> omega
    have := single h
    unfold missing chance
    simp only [List.not_mem_nil,if_false]
    split <;> (try split) <;> (try split) <;> omega
  | cons p S ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    specialize ih nd (fun r h => pr r (List.mem_cons_of_mem _ h))
    have e := missing_step hq ha hb qa qb ab (pr p (by simp)) np d
    rw [capacity,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^S.length),
      ←Nat.mul_assoc (missing ..),Nat.mul_comm (missing ..) 2,←e,Nat.add_mul]
    have := ih d
    have := ih (d*p)
    rw [Nat.mul_add 4,←Nat.mul_assoc 12,show 12*2=12+12 by decide,Nat.add_mul]
    omega

theorem arm_price (hq : Leaf q) (ha : Leaf a) (hb : Leaf b)
    (qa : q ≠ a) (qb : q ≠ b) (ab : a ≠ b)
    (rule : ∀ n, repeated U n → q ∣ n ∨ (a ∣ n ∧ b ∣ n))
    (nd : S.Nodup) (pr : ∀ p ∈ S, Leaf p) (hp : Leaf p)
    (pq : p ≠ q) (pa : p ≠ a) (pb : p ≠ b) (nr : ¬repeated U p) :
    2*capacity (copies [1,3,6] U) S p - sched p ≤ regular p S.length := by
  have bound := arm_capacity hq ha hb qa qb ab rule nd pr p
  have l : 3 ≤ missing q a b p S ∧ (S.length ≤ 2 → 4 ≤ missing q a b p S) := by
    have no : ¬ (q ∈ S ∧ a ∈ S ∧ b ∈ S ∧ S.length ≤ 2) := by
      rcases S with _|⟨x,_|⟨y,_|⟨z,S⟩⟩⟩ <;> simp <;> grind
    have u : ¬q ∣ p := fun d => pq (leaf_eq hq hp d).symm
    have v : ¬a ∣ p := fun d => pa (leaf_eq ha hp d).symm
    have w : ¬b ∣ p := fun d => pb (leaf_eq hb hp d).symm
    simp only [missing,chance,if_neg u,if_neg v,if_neg w]
    split <;> split <;> split <;> grind
  unfold regular
  split
  · rename_i e
    have := sparse_count nr S
    have : hits U p S ≤ S.length := List.length_filter_le ..
    rw [e] at *
    simp only [Nat.pow_zero] at *
    omega
  split
  · rename_i h
    have := Nat.mul_le_mul_right (2^S.length) (l.2 h)
    omega
  have := Nat.mul_le_mul_right (2^S.length) l.1
  omega

end NDCSGeneral.Q3.DP
