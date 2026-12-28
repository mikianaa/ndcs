import NDCSGeneral.Q3.Retain

namespace NDCSGeneral.Q3.Pure
open Classical Sieve

abbrev Label := Nat × Nat
abbrev Digits := Label → Nat → Nat

structure Kept (F : Label → Prop) (d : Digits) (L : List Label)
    (r m v : Nat) (A : List Nat) (B : Nat → List Nat) : Prop where
  rows : A.Nodup
  size : A.length = r
  seven : ∀ a ∈ A, a < 7 ∧ ∀ i ∈ L, F i → i.2 = 7 → d i 7 ≠ a
  cols : ∀ a ∈ A, (B a).Nodup ∧ 1 ≤ (B a).length ∧ (B a).length ≤ m
  eleven : ∀ a ∈ A, ∀ b ∈ B a, b < 11 ∧ ∀ i ∈ L, F i →
    i.2 = 11 ∨ i.2 = 77 ∧ d i 7 = a → d i 11 ≠ b
  size2 : tally A (fun a => (B a).length) + v = r*m

theorem retain {F : Label → Prop} (d : Digits) {L : List Label} {r m v : Nat}
    (hr : 1 ≤ r) (hv : v < m)
    (x : Sieve.count L (fun i => F i ∧ i.2 = 7) + r ≤ 7)
    (y : Sieve.count L (fun i => F i ∧ i.2 = 11) + m ≤ 11)
    (z : Sieve.count L (fun i => F i ∧ i.2 = 77) ≤ v) :
    ∃ A B, Kept F d L r m v A B := by
  obtain ⟨A,nd,len,ha⟩ := choose_digits L _ (fun i => d i 7) x
  let cost := fun a => Sieve.count L (fun i => (F i ∧ i.2 = 77) ∧ d i 7 = a)
  have budget : tally A cost ≤ v := Nat.le_trans (label_budget nd _ _ _) z
  obtain ⟨t,ht,he⟩ : ∃ t : Nat → Nat, (∀ a ∈ A, cost a ≤ t a ∧ t a ≤ v) ∧ tally A t = v := by
    cases A with
    | nil => simp at len; omega
    | cons a A =>
      rw [tally_cons] at budget
      obtain ⟨na,_⟩ := List.nodup_cons.mp nd
      let t := fun b => if b=a then v-tally A cost else cost b
      have eq : tally A t = tally A cost :=
        tally_eq fun b hb => if_neg (by rintro rfl; contradiction)
      refine ⟨t,?_,by rw [tally_cons,eq]; simp only [t,↓reduceIte]; omega⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · simp only [t,↓reduceIte]; omega
      have le := one_le cost hb
      simp only [t,if_neg (show b ≠ a by rintro rfl; contradiction)]; omega
  let bad := fun a (i : Label) => F i ∧ (i.2 = 11 ∨ i.2 = 77 ∧ d i 7 = a)
  have pick (a) (u : a ∈ A) : ∃ C : List Nat, C.Nodup ∧ C.length = m-t a ∧
      ∀ b ∈ C, b < 11 ∧ ∀ i ∈ L, bad a i → d i 11 ≠ b := by
    apply choose_digits
    have split (K : List Label) : Sieve.count K (bad a) ≤
        Sieve.count K (fun i => F i ∧ i.2 = 11) +
        Sieve.count K (fun i => (F i ∧ i.2 = 77) ∧ d i 7 = a) := by
      induction K with
      | nil => exact Nat.le_refl _
      | cons i K ih => simp only [count_cons,bad] at ih ⊢; split <;> split <;> split <;> grind
    have e := split L
    have l := ht a u
    unfold cost at l
    omega
  let B := fun a => if h : a ∈ A then choose (pick a h) else []
  have spec (a) (u : a ∈ A) : (B a).Nodup ∧ (B a).length = m-t a ∧
      ∀ b ∈ B a, b < 11 ∧ ∀ i ∈ L, bad a i → d i 11 ≠ b := by
    simpa only [B,dif_pos u] using choose_spec (pick a u)
  refine ⟨A,B,nd,len,fun a h => ⟨(ha a h).1,fun i l f e => (ha a h).2 i l ⟨f,e⟩⟩,?_,?_,?_⟩
  · intro a h
    have := ht a h
    exact ⟨(spec a h).1,by rw [(spec a h).2.1]; omega,by rw [(spec a h).2.1]; omega⟩
  · intro a h b k
    have q := (spec a h).2.2 b k
    exact ⟨q.1,fun i l f e => q.2 i l ⟨f,e⟩⟩
  rw [←he,←tally_add,←len,←tally_const]
  apply tally_eq
  intro a h
  have := ht a h; rw [(spec a h).2.1]; omega

end NDCSGeneral.Q3.Pure
