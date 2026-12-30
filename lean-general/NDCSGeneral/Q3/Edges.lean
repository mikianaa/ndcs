import NDCSGeneral.Q3.Prefix
import NDCSGeneral.Q3.Prices

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {τ : Nat → Nat} {X : List Nat} {p q e W A : Nat}

theorem bill_add (f g : Nat → Test) (X S : List Nat) :
    bill τ (fun p S => f p S + g p S) X S = bill τ f X S + bill τ g X S := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih => simp only [bill,ih,Nat.add_mul,Nat.mul_add]; omega

theorem bill_mono {f g : Nat → Test} {S : List Nat}
    (h : ∀ p ∈ X, ∀ R, (∀ q ∈ R, q ∈ S ∨ q ∈ X) → f p R ≤ g p R) :
    bill τ f X S ≤ bill τ g X S := by
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    rw [bill,bill]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (h _ (by simp) S (fun _ z => .inl z)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (ih ?_)) (Nat.mul_le_mul_left _ (ih ?_)))
    all_goals
      intro a ha R hr
      apply h _ (List.mem_cons_of_mem _ ha)
      intro q hq
      have := hr q hq
      simp only [List.mem_cons] at *
      grind

theorem bill_vanish {f : Nat → Test} (S : List Nat) (h : ∀ p ∈ X, ∀ R, f p R = 0) :
    bill τ f X S = 0 := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih =>
    simp only [bill,h p (by simp),ih _ (fun q e => h q (List.mem_cons_of_mem _ e))]
    simp

def pairFee (e p : Nat) (S : List Nat) :=
  2*(S.filter fun q => p*q == e).length

def single (e q p : Nat) (_ : List Nat) := if p*q = e then 2 else 0

theorem insert_pair (e q : Nat) (X S : List Nat) :
    bill τ (pairFee e) X (q::S) =
      bill τ (pairFee e) X S + bill τ (single e q) X [] := by
  suffices ∀ L M R, (∀ a, pairFee e a L = pairFee e a M + single e q a R) →
      bill τ (pairFee e) X L = bill τ (pairFee e) X M + bill τ (single e q) X R by
    apply this
    intro a
    simp [pairFee,single,List.filter_cons]
    split <;> simp <;> omega
  induction X with
  | nil => intros; rfl
  | cons a X ih =>
    intro L M R h
    have hh : ∀ b, pairFee e b (a::L) = pairFee e b (a::M) + single e q b (a::R) := by
      intro b
      specialize h b
      simp [pairFee,single,List.filter_cons] at h ⊢
      split <;> (try simp only [List.length_cons]) <;> omega
    rw [bill,bill,bill,h,ih _ _ _ hh,ih _ _ _ h]
    grind

theorem pair_step (e p : Nat) (X : List Nat) (v : valid τ (p::X)) :
    bill τ (pairFee e) (p::X) [] =
    (2*p-τ p)*bill τ (pairFee e) X [] + 2*bill τ (single e p) X [] := by
  have h := v p (by simp)
  rw [bill,insert_pair,show pairFee e p [] = 0 by rfl,Nat.zero_mul,Nat.zero_add,
    Nat.mul_add, Nat.add_right_comm,← Nat.add_mul,show 2+(2*p-τ p-2) = 2*p-τ p by omega]

theorem single_price (hp : 0 < p) (eq : q*p = e) (nd : X.Nodup) (v : valid τ X) :
    (2*q-τ q)*bill τ (single e p) X [] ≤ 2*den τ X := by
  induction X with
  | nil => simp [bill]
  | cons a X ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have hd := v a (by simp)
    have same (Y L M : List Nat) : bill τ (single e p) Y L = bill τ (single e p) Y M := by
      induction Y generalizing L M with
      | nil => rfl
      | cons b X step =>
        rw [bill,bill]
        rw [step (L := b::L) (M := b::M),step (L := L) (M := M)]
        rfl
    rw [bill,same X [a] [],← Nat.add_mul,show 2+(2*a-τ a-2) = 2*a-τ a by omega,den]
    by_cases h : a = q
    · subst a
      have z : bill τ (single e p) X [] = 0 := by
        apply bill_vanish
        intro b hb R
        exact if_neg (fun (he : b*p = e) => na ((Nat.mul_right_cancel hp (he.trans eq.symm)) ▸ hb))
      simp [z,single,eq,Nat.mul_left_comm]
    have hn : a*p ≠ e := fun he => h (Nat.mul_right_cancel hp (he.trans eq.symm))
    simp only [single,if_neg hn,Nat.zero_mul,Nat.zero_add]
    rw [Nat.mul_left_comm,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (ih nd (valid_cons v))


theorem no_pair (h : ∀ a ∈ X, ∀ b ∈ X, a*b ≠ e) (v : valid τ X) :
    bill τ (pairFee e) X [] = 0 := by
  induction X with
  | nil => rfl
  | cons p X ih =>
    have z : bill τ (single e p) X [] = 0 := by
      apply bill_vanish
      intro a ha R
      exact if_neg (h _ (List.mem_cons_of_mem _ ha) _ (by simp))
    rw [pair_step _ _ _ v,z,ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha)
      b (List.mem_cons_of_mem _ hb)) (valid_cons v)]
    simp

/-- An unordered prime product can be charged at only one ordered pair of stages. -/
theorem pair_bound (nd : X.Nodup) (pr : ∀ p ∈ X, Leaf p) (v : valid τ X)
    (price : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → q*p = e →
      4*W ≤ A*(2*p-τ p)*(2*q-τ q)) :
    W*bill τ (pairFee e) X [] ≤ A*den τ X := by
  induction X with
  | nil => simp [bill]
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have ps := fun a (ha : a ∈ X) => pr a (List.mem_cons_of_mem _ ha)
    rw [pair_step _ _ _ v,den]
    by_cases hit : ∃ q ∈ X, q*p = e
    · obtain ⟨q,hq,eq⟩ := hit
      have z : bill τ (pairFee e) X [] = 0 := by
        apply no_pair _ (valid_cons v)
        intro a ha b hb he
        have dv : p ∣ a*b := by rw [he,←eq]; exact Nat.dvd_mul_left ..
        rcases leaf_mul hp (ps _ ha) (ps _ hb) dv with rfl|rfl <;> contradiction
      rw [z,Nat.mul_zero,Nat.zero_add]
      have bound := price p (by simp) q (List.mem_cons_of_mem _ hq)
        (by rintro rfl; contradiction) eq
      have hh := single_price (by have := hp.1; omega : 0 < p) eq nd (valid_cons v)
      have pos : 0 < 2*q-τ q := by have := v q (List.mem_cons_of_mem _ hq); omega
      apply Nat.le_of_mul_le_mul_left _ pos
      calc
        _ = (W*2)*((2*q-τ q)*bill τ (single e p) X []) := by ac_rfl
        _ ≤ (W*2)*(2*den τ X) := Nat.mul_le_mul_left _ hh
        _ = 4*W*den τ X := by grind
        _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ bound) (Nat.le_of_eq (by ac_rfl))
    have z : bill τ (single e p) X [] = 0 := by
      apply bill_vanish
      intro a ha R
      exact if_neg (show a*p ≠ e from fun he => hit ⟨a,ha,he⟩)
    rw [z,Nat.mul_zero,Nat.add_zero,Nat.mul_left_comm W,Nat.mul_left_comm A]
    exact Nat.mul_le_mul_left _ (ih nd ps (valid_cons v)
      (fun a ha b hb => price a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

end NDCSGeneral.Q3.DP
