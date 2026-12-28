import NDCSGeneral.Q3.AfterPrefix

namespace NDCSGeneral.Q3.After
open DP Sieve Three Grid Twenty Pure

abbrev ShapeFn := Nat → Nat
abbrev LinearBill := Nat → ShapeFn → Nat

structure Positive (A : LinearBill) (M : Nat) : Prop where
  plus : ∀ n f g, A n (fun x => f x + g x) = A n f + A n g
  times : ∀ n c f, A n (fun x => c*f x) = c*A n f
  mono : ∀ n f g, (∀ x, x ≤ M → f x ≤ g x) → A n f ≤ A n g

/-- Exact non-normalized ordinary shape assigned to product n, including
the pivot. The exponent counts ordinary successes only. -/
def component (Y : Trials) (n : Nat) : ShapeFn := fun x =>
  thin policy (fun p j d => if n = d then scaleAt p j x else 0) Y 0 1

def Supports (L : List Nat) : Trials → Nat → Prop
  | [], _ => True
  | p::Y, d => d*p ∈ L ∧ Supports L Y (d*p) ∧ Supports L Y d

def productList : Trials → Nat → List Nat
  | [], _ => []
  | p::Y, d => d*p :: (productList Y (d*p) ++ productList Y d)

theorem products_cover (Y : Trials) (d : Nat) {L : List Nat}
    (h : productList Y d ⊆ L) : Supports L Y d := by
  induction Y generalizing d with
  | nil => trivial
  | cons p Y ih =>
    simp only [productList] at h
    exact ⟨h (by simp),ih _ (fun _ m => h (by simp [m])),ih _ (fun _ m => h (by simp [m]))⟩

variable {A : LinearBill} {M : Nat} {Y : Trials} {L : List Nat}

theorem linear_sum (b : Positive A M) (n : Nat) (G : List ShapeFn) (c : ShapeFn → Nat) :
    A n (fun x => tally G (fun g => c g * g x)) = tally G (fun g => c g * A n g) := by
  induction G with
  | nil => simpa only [tally,List.map_nil,List.sum_nil,Nat.zero_mul] using b.times n 0 id
  | cons g G ih => simp only [tally_cons,b.plus,b.times,ih]

theorem separate_products (b : Positive A M) (Y : Trials) (j d : Nat) (ok : Supports L Y d) :
    thin policy (fun p i u => A u (scaleAt p i)) Y j d ≤
      tally L (fun n => A n (fun x =>
        thin policy (fun p i u => if n = u then scaleAt p i x else 0) Y j d)) := by
  induction Y generalizing j d with
  | nil => exact Nat.zero_le _
  | cons p Y ih =>
    obtain ⟨m,l,h⟩ := ok
    simp only [thin,b.plus,Nat.mul_comm _ (den policy Y),b.times,tally_add,tally_mul]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ ?_) (ih _ _ l)) (ih _ _ h)) (Nat.mul_le_mul_left _ (ih _ _ h))
    exact Nat.le_trans (Nat.le_of_eq (by simp)) (one_le
      (fun n => A n (fun x => if n = d*p then scaleAt p j x else 0)) m)

theorem exchange {α β : Type} (L : List α) (G : List β) (f : α → β → Nat) :
    tally L (fun n => tally G (f n)) = tally G (fun g => tally L (fun n => f n g)) := by
  induction L with
  | nil => simp [show ∀ (g : β), tally ([] : List α) (fun n => f n g) = 0 by intro; rfl,tally_const]; rfl
  | cons n L ih => simp only [tally_cons,tally_add,ih]

/-- Nonnegative integer shares allow the same shape to be used on
unrelated products, without identifying their actual allocations. -/
structure Grouping (M : Nat) (Y : Trials) (L : List Nat) (G : List ShapeFn) (D B : Nat)
    (share : Nat → ShapeFn → Nat) : Prop where
  cover : Supports L Y 1
  majorize : ∀ n ∈ L, ∀ x, x ≤ M → D * component Y n x ≤ tally G (fun g => share n g * g x)
  budget : ∀ g ∈ G, tally L (fun n => share n g) ≤ B

theorem transport {G : List ShapeFn} {D B : Nat} {share : Nat → ShapeFn → Nat}
    (s : Grouping M Y L G D B share) (b : Positive A M) (cost : ShapeFn → Nat)
    (ub : ∀ g ∈ G, ∀ n ∈ L, A n g ≤ cost g) :
    D * thin policy (fun p j n => A n (scaleAt p j)) Y 0 1 ≤ B * tally G cost := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (separate_products b Y 0 1 s.cover))
  rw [←tally_mul,←tally_mul]
  have lo (n : Nat) (hn : n ∈ L) :
      D * A n (component Y n) ≤ tally G (fun g => share n g * A n g) := by
    rw [←b.times,←linear_sum b]
    exact b.mono n _ _ (s.majorize n hn)
  apply Nat.le_trans (tally_le lo)
  rw [exchange L G (fun n g => share n g * A n g)]
  apply tally_le
  intro g hg
  apply Nat.le_trans _ (Nat.mul_le_mul_right (cost g) (s.budget g hg))
  rw [Nat.mul_comm _ (cost g),←tally_mul]
  apply tally_le
  intro n hn
  rw [Nat.mul_comm (cost g)]
  exact Nat.mul_le_mul_left _ (ub g hg n hn)

end NDCSGeneral.Q3.After
