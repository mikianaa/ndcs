import NDCSGeneral.Q3.Pass06

namespace NDCSGeneral.Q3.Pure
open Classical Sieve
variable {α : Type} {L : List α}

def tally (L : List α) (f : α → Nat) := (L.map f).sum

theorem tally_cons (i : α) (L : List α) (f : α → Nat) :
    tally (i::L) f = f i + tally L f := by simp [tally]

theorem tally_add (L : List α) (f g : α → Nat) :
    tally L (fun i => f i + g i) = tally L f + tally L g := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [tally_cons,ih,tally_cons,tally_cons]; omega

theorem tally_mul (L : List α) (k : Nat) (f : α → Nat) :
    tally L (fun i => k*f i) = k*tally L f := by
  induction L with
  | nil => simp [tally]
  | cons i L ih => rw [tally_cons,ih,tally_cons,Nat.mul_add]

theorem tally_const (L : List α) (k : Nat) : tally L (fun _ => k) = L.length*k := by
  induction L with
  | nil => simp [tally]
  | cons i L ih => rw [tally_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem tally_le {f g : α → Nat} (h : ∀ a ∈ L, f a ≤ g a) : tally L f ≤ tally L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    rw [tally_cons,tally_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j m => h _ (List.mem_cons_of_mem _ m))

theorem tally_eq {f g : α → Nat} (h : ∀ a ∈ L, f a = g a) : tally L f = tally L g :=
  Nat.le_antisymm (tally_le fun i m => Nat.le_of_eq (h i m)) (tally_le fun i m => Nat.le_of_eq (h i m).symm)

theorem one_le (f : α → Nat) {i : α} (m : i ∈ L) : f i ≤ tally L f := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [tally_cons]
    rcases List.mem_cons.mp m with rfl|h
    · omega
    specialize ih h; omega

theorem count_cons (i : α) (L : List α) (F : α → Prop) :
    Sieve.count (i::L) F = (if F i then 1 else 0) + Sieve.count L F := by
  by_cases v : F i <;> simp [Sieve.count,v,Nat.add_comm]

theorem once {A : List Nat} (nd : A.Nodup) (k : Nat) :
    tally A (fun a => if k = a then 1 else 0) ≤ 1 := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons i A ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [tally_cons]
    by_cases h : k=i
    · have z : tally A (fun a => if k = a then 1 else 0) = tally A (fun _ => 0) :=
        tally_eq fun a ha => if_neg (by rintro rfl; exact ne (h ▸ ha))
      rw [z,tally_const,Nat.mul_zero,if_pos h]; decide
    simpa [h] using ih nd

theorem label_budget {A : List Nat} (nd : A.Nodup) (F : α → Prop) (d : α → Nat) (L : List α) :
    tally A (fun a => Sieve.count L (fun i => F i ∧ d i = a)) ≤ Sieve.count L F := by
  induction L with
  | nil =>
    change tally A (fun _ => 0) ≤ 0
    simp [tally_const]
  | cons i L ih =>
    simp only [count_cons,tally_add]
    apply Nat.add_le_add _ ih
    by_cases h : F i
    · simpa [h] using once nd (d i)
    simp [h,tally_const]

theorem choose_digits (L : List α) (F : α → Prop) (d : α → Nat) {r p : Nat}
    (h : Sieve.count L F + r ≤ p) :
    ∃ A : List Nat, A.Nodup ∧ A.length = r ∧
      ∀ a ∈ A, a < p ∧ ∀ i ∈ L, F i → d i ≠ a := by
  let good := fun a => ∀ i ∈ L, F i → d i ≠ a
  let G := (List.range p).filter fun a => decide (good a)
  have bound (A : List Nat) : A.length ≤
      (A.filter fun a => decide (good a)).length +
      tally A (fun a => Sieve.count L (fun i => F i ∧ d i = a)) := by
    induction A with
    | nil => exact Nat.zero_le _
    | cons a A ih =>
      rw [tally_cons,List.length_cons,List.filter_cons]
      by_cases e : good a
      · simp only [decide_eq_true e,↓reduceIte,List.length_cons]; omega
      have pos : 0 < Sieve.count L (fun i => F i ∧ d i = a) := by
        unfold Sieve.count
        apply List.length_pos_iff.mpr
        intro z
        apply e
        intro i m f t
        have bad := List.filter_eq_nil_iff.mp z i m
        simp only [decide_eq_true_eq] at bad
        exact bad ⟨f,t⟩
      simp [e]; omega
  have len : r ≤ G.length := by
    have k := bound (List.range p)
    have := label_budget (List.nodup_range (n := p)) F d L
    rw [List.length_range] at k
    unfold G; omega
  refine ⟨G.take r,(List.nodup_range.filter _).take,by simp [Nat.min_eq_left len],?_⟩
  intro a ha
  obtain ⟨lt,e⟩ := List.mem_filter.mp (List.mem_of_mem_take ha : a ∈ G)
  exact ⟨List.mem_range.mp lt,of_decide_eq_true e⟩

end NDCSGeneral.Q3.Pure
