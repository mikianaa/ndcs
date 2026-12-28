import NDCSGeneral.Q3.Coordinates
import NDCSGeneral.Q3.P6

namespace NDCSGeneral.Q3
open Classical

def Bound (s : Family) (N : Nat) := ∀ d, s.mem d → d ≤ N

variable {s : Family} {b r z : Int} {k t u N : Nat}

theorem Slot.le (lim : Bound s N) (h : Slot s b r k t) : t ≤ N :=
  Nat.le_trans (Nat.le_of_dvd (by have := s.gt _ h.1; omega) (Nat.dvd_mul_left ..)) (lim _ h.1)

noncomputable def firstDigit (P : Prop) (a c : Int) := if P then a else c

def extra (P Q : Prop) (a c : Int) (t : Nat) := P ∧ Q ∧ ¬InClass a t c

theorem merge_classes {P Q : Prop} {a c y : Int} :
    ((P ∨ Q) ∧ InClass (firstDigit P a c) t y ∨ extra P Q a c t ∧ InClass c t y) ↔
    (P ∧ InClass a t y ∨ Q ∧ InClass c t y) := by
  unfold firstDigit extra InClass
  split <;> grind

/-- The even source is promoted only if the odd one is absent.
Tags 0,1 are base and A. Tags 2,3 are B and C. -/
def Tagged (s : Family) (b r : Int) (j t : Nat) := Ordinary t ∧
  match j with
  | 0 => Slot s b r 1 t ∨ Slot s b r 2 t
  | 1 => extra (Slot s b r 1 t) (Slot s b r 2 t) (s.a (1*t)) (s.a (2*t)) t
  | 2 => Slot s b r 3 t ∨ Slot s b r 6 t
  | 3 => extra (Slot s b r 3 t) (Slot s b r 6 t) (s.a (3*t)) (s.a (6*t)) t
  | _ => False

noncomputable def tagDigit (s : Family) (b r : Int) (j t : Nat) :=
  match j with
  | 0 => firstDigit (Slot s b r 1 t) (s.a (1*t)) (s.a (2*t))
  | 1 => s.a (2*t)
  | 2 => firstDigit (Slot s b r 3 t) (s.a (3*t)) (s.a (6*t))
  | _ => s.a (6*t)

theorem tag_unique {i j : Nat × Nat} (hi : Tagged s b r i.1 i.2)
    (hj : Tagged s b r j.1 j.2) (he : i.1 = j.1)
    (hs : ∀ p, Leaf p → (p ∣ i.2 ↔ p ∣ j.2)) : i = j :=
  Prod.ext he (support_unique hi.1 hj.1 hs)

theorem extra_distinct {j : Nat} (h : Tagged s b r (j+1) t) (hj : j = 0 ∨ j = 2) :
    Tagged s b r j t ∧ ∃ p, Leaf p ∧ p ∣ t ∧
      ¬InClass (tagDigit s b r j t) p (tagDigit s b r (j+1) t) := by
  have ne : ¬InClass (tagDigit s b r j t) t (tagDigit s b r (j+1) t) := by
    rcases hj with rfl|rfl <;> simp only [tagDigit,firstDigit,if_pos h.2.1] <;> exact h.2.2.2
  constructor
  · rcases hj with rfl|rfl <;> exact ⟨h.1,.inl h.2.1⟩
  apply Classical.byContradiction
  intro hn
  exact ne ((tuple_iff h.1 _ _).mpr fun p hp hd => Classical.byContradiction
    (fun h' => hn ⟨p,hp,hd,h'⟩))

theorem tag_covers (cov : Covers s) (good : Good s b r) (lim : Bound s N) (y : Int) :
    ∃ j t, j ∈ [0,1,2,3] ∧ t ≤ N ∧ Tagged s b r j t ∧ InClass (tagDigit s b r j t) t y := by
  obtain ⟨k,t,hk,ht,hs,hx⟩ := slice_covers cov good y
  have le := Slot.le lim hs
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨0,t,by decide,le,⟨ht,.inl hs⟩,by simpa [tagDigit,firstDigit,hs] using hx⟩
  · rcases (merge_classes (P := Slot s b r 1 t) (a := s.a (1*t))).mpr
        (.inr ⟨hs,hx⟩) with ⟨h,d⟩|⟨h,d⟩
    · exact ⟨0,t,by decide,le,⟨ht,h⟩,d⟩
    exact ⟨1,t,by decide,le,⟨ht,h⟩,d⟩
  · exact ⟨2,t,by decide,le,⟨ht,.inl hs⟩,by simpa [tagDigit,firstDigit,hs] using hx⟩
  rcases (merge_classes (P := Slot s b r 3 t) (a := s.a (3*t))).mpr
      (.inr ⟨hs,hx⟩) with ⟨h,d⟩|⟨h,d⟩
  · exact ⟨2,t,by decide,le,⟨ht,h⟩,d⟩
  exact ⟨3,t,by decide,le,⟨ht,h⟩,d⟩

theorem tag_charge (cov : Covers s) (good : Good s b r) (lim : Bound s N)
    {τ : Nat → Nat} (hv : Sieve.valid τ (primes 5 N)) :
    Sieve.den τ (primes 5 N) ≤ charge [0,1,2,3] N τ (Tagged s b r) :=
  charge_lower (tagDigit s b r) hv (fun _ _ h => h.1) (tag_covers cov good lim)

theorem literal_charge (cov : Covers s) (good : Good s b r) (lim : Bound s N)
    {τ : Nat → Nat} (hv : Sieve.valid τ (primes 5 N)) :
    Sieve.den τ (primes 5 N) ≤ charge [1,2,3,6] N τ
      (fun k t => Ordinary t ∧ Slot s b r k t) := by
  apply charge_lower (fun k t => s.a (k*t)) hv (fun _ _ h => h.1)
  intro y
  obtain ⟨k,t,hk,ht,hs,hx⟩ := slice_covers cov good y
  exact ⟨k,t,by simpa using hk,Slot.le lim hs,⟨ht,hs⟩,hx⟩

theorem tagA_row (h : Tagged s b r 1 t) : Tagged s b z 1 t := by
  simpa [Tagged,extra,Slot] using h

theorem leaf5 : Leaf 5 := by
  refine ⟨by decide,?_⟩
  intro k hk
  have := Nat.le_of_dvd (by decide : 0 < 5) hk
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem tagA_five : Tagged s b r 1 5 ↔ AtFive s b := by
  have ho := leaf5.ordinary
  simp [Tagged,ho,extra,Slot,AtFive,InClass,and_assoc,ne_comm]

theorem tagB_inter (cl : Clean s) (ns : NoSix s)
    (h : Tagged s b r 2 t) (g : Tagged s b r 2 u) : Nat.gcd t u ≠ 1 := by
  rcases h.2 with a|a <;> rcases g.2 with c|c
  · exact bb cl h.1 a c
  · exact bc cl h.1 a c
  · rw [Nat.gcd_comm]; exact bc cl g.1 c a
  exact cc (fun ⟨x,hx,_⟩ => ns x hx) h.1 a c

theorem tagAC_inter (cl : Clean s) (ns : NoSix s)
    (h : Tagged s b r 1 t ∨ Tagged s b r 3 t)
    (g : Tagged s b r 1 u ∨ Tagged s b r 3 u) : Nat.gcd t u ≠ 1 := by
  rcases h with h|h <;> rcases g with g|g
  · exact aa cl h.1 h.2.2.1 g.2.2.1
  · exact ac cl h.1 h.2.2.1 g.2.2.1
  · rw [Nat.gcd_comm]; exact ac cl g.1 g.2.2.1 h.2.2.1
  exact cc (fun ⟨x,hx,_⟩ => ns x hx) h.1 h.2.2.1 g.2.2.1

theorem tagC_sub (h : Tagged s b r 3 t) : Tagged s b r 2 t :=
  ⟨h.1,.inl h.2.1⟩

/-- In the absence of A the merged base is one residue per t, even
when its only literal origin was even. -/
theorem tagA_exists (T : TripleRepeat) (cov : Covers s) (cl : Clean s)
    (ns : NoSix s) (good : Good s b r) : ∃ t, Tagged s b r 1 t := by
  apply Classical.byContradiction
  intro none
  obtain ⟨N,hN⟩ := s.finite
  let j (k : Nat) := if k = 1 then 0 else if k = 3 then 2 else 3
  obtain ⟨t,u,_,_,hg,_,ht,_,hu⟩ := T N (fun k => Tagged s b r (j k))
    (fun k => tagDigit s b r (j k)) (by
      intro y
      obtain ⟨i,t,hi,le,h,d⟩ := tag_covers cov good hN y
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl
      · exact ⟨1,t,by decide,le,h.1,h,d⟩
      · exact False.elim (none ⟨t,h⟩)
      · exact ⟨3,t,by decide,le,h.1,h,d⟩
      exact ⟨6,t,by decide,le,h.1,h,d⟩)
  apply tagB_inter cl ns (t := t) (u := u) (b := b) (r := r) ht _ hg
  rcases hu with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩
  · exact h
  · exact tagC_sub h
  exact h

end NDCSGeneral.Q3
