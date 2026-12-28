import NDCSGeneral.Q3.TwoRestore

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

variable {s : Family} {b r z : Int} {a c p n : Nat} {D S : List Nat}

/-- Only actual ternary slots returned by the two point origins count. -/
def Point (s : Family) (b r : Int) (a : Nat) :=
  Usable a ∧ (Slot s b r 3 (5*a) ∨ Slot s (s.a (30*a)) r 6 (5*a))

theorem point_rule (cl : Clean s) (ha : Point s b z a) (e : Extra s b z n) : a ∣ n := by
  apply ha.1.1.dvd_of_gcd
  rw [Nat.gcd_comm]
  rcases ha.2 with u|u
  · exact row_meets cl e.2 e.1 (.inl u)
  exact row_meets cl (b := s.a (30*a)) ⟨e.2.1,by intros; omega,e.2.2.2⟩ e.1 (.inr u)

def Needs (s : Family) (b z : Int) (D : List Nat) :=
  ∀ n, Extra s b z n → ∀ a ∈ D, a ∣ n

theorem needs_cap (md : D.Nodup) (pr : ∀ q ∈ D, Leaf q) (req : Needs s b z D)
    (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (n : Nat) :
    2^D.length * capacity (more s b z) S n ≤ odds n S D * 2^S.length := by
  induction S generalizing n with
  | nil =>
    by_cases e : Extra s b z n
    · rw [odds_all (req n e)]; simp [capacity,more,bit,e]
    simp [capacity,more,bit,e]
  | cons q S ih =>
    obtain ⟨nq,ns⟩ := List.nodup_cons.mp ns
    specialize ih ns (fun x m => ps x (List.mem_cons_of_mem _ m))
    rw [capacity,List.length_cons,Nat.pow_succ,Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add (ih n) (ih (n*q)))
    rw [←Nat.add_mul,odds_step md pr (ps q (by simp)) nq]
    exact Nat.le_of_eq (by ac_rfl)

theorem odds_gate (hp : Leaf p) (pd : p ∉ D) (pr : ∀ q ∈ D, Leaf q) :
    odds p S D = if D ⊆ S then 1 else 0 := by
  induction D with
  | nil => simp [odds]
  | cons a D ih =>
    obtain ⟨ne,np⟩ := show p ≠ a ∧ p ∉ D by simpa using pd
    have na : ¬a ∣ p := fun d => ne (leaf_eq (pr _ (by simp)) hp d).symm
    simp only [odds,chance,if_neg na,ih np (fun q m => pr q (List.mem_cons_of_mem _ m)),
      List.cons_subset]
    split <;> simp [*]

theorem needs_gate (md : D.Nodup) (pr : ∀ q ∈ D, Leaf q) (req : Needs s b z D)
    (ns : S.Nodup) (ps : ∀ q ∈ S, Leaf q) (hp : Leaf p) (pd : p ∉ D) :
    addition (schedule p) (2^S.length) (capacity (more s b z) S p) ≤
      gate D (bonus (schedule p) D.length) S := by
  have h := needs_cap md pr req ns ps p
  rw [odds_gate hp pd pr] at h
  have pos : 0 < (2:Nat)^D.length := Nat.pow_pos (by decide)
  unfold gate
  split
  · next sub =>
      rw [if_pos sub,Nat.one_mul] at h
      have e : capacity (more s b z) S p ≤ 2^(S.length-D.length) := by
        apply Nat.le_of_mul_le_mul_left _ pos
        rw [←Nat.pow_add]
        exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))
      unfold bonus addition
      omega
  next no =>
    rw [if_neg no,Nat.zero_mul] at h
    have v : capacity (more s b z) S p ≤ 0 := by
      apply Nat.le_of_mul_le_mul_left _ pos; rw [Nat.mul_zero]; exact h
    rw [Nat.eq_zero_of_le_zero v]
    unfold addition
    omega

noncomputable def bothRows (s : Family) (b r z : Int) (p : Nat) (S : List Nat) :=
  row s b r 1 p S + row s b z 2 p S

structure Layout (s : Family) (b r z : Int) : Prop where
  ne : r%3 ≠ z%3
  empty : ∀ u, more s b r u = 0
  nonsingle : ¬Short s b z 1

theorem paired_bound (h : Layout s b r z) (p : Nat) (S : List Nat) :
    bothRows s b r z p S ≤ baseCost (schedule p) (2^S.length) +
      addition (schedule p) (2^S.length) (capacity (more s b z) S p) := by
  obtain ⟨a,d,c⟩ := pool_caps s h.ne p S
  have zero : capacity (more s b r) S p = 0 := by
    rw [funext h.empty,constant_cap,Nat.mul_zero]
  simp only [bothRows,row,zero,Nat.add_zero,Nat.one_mul,baseCost,addition]
  have := five_hinges (y := capacity (more s b z) S p) a d c (schedule p)
  omega

theorem paired_late (h : Layout s b r z) (hp : Leaf p) (S : List Nat) :
    bothRows s b r z p S ≤ sixFee p S.length := by
  have no : ¬ Extra s b z p := fun e => h.nonsingle (short_one.mpr ⟨p,hp,e⟩)
  have m := omit_pivot (p := p) (f := more s b z) (fun _ => bit_le _) (by simp [more,bit,no]) S
  have := paired_bound h p S
  unfold baseCost addition at this
  simp only [sixFee]
  omega

end NDCSGeneral.Q3.Cells
