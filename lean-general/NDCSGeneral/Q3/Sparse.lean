import NDCSGeneral.Q3.Edges

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {τ : Nat → Nat} {X : List Nat} {U : Slots} {p q a b c : Nat}

def base (τ : Nat → Nat) (p j : Nat) := 2*(3*2^j-2-j)-τ p

theorem base_cap (p j : Nat) : base τ p j ≤ 2*3*2^j := by unfold base; omega

theorem sparse_hinge (nr : ¬repeated U p) (S : List Nat) :
    2*capacity (copies [1,3,6] U) S p - τ p ≤ base τ p S.length + 2*hits U p S := by
  by_cases h : S.length = 0
  · have := sparse_count nr S
    unfold base
    omega
  have k : hits U p S ≤ S.length := List.length_filter_le ..
  have ch := sparse_price nr S (τ p)
  dsimp only at ch
  let x := 3*2^S.length-2-S.length
  have lift := Nat.mul_le_mul_left (hits U p S)
    (show 2*(x+S.length)-τ p ≤ 2*x-τ p + 2*S.length by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
  apply Nat.le_trans ch
  change (S.length-hits U p S)*(2*x-τ p) + _ ≤ S.length*((2*x-τ p)+_)
  apply Nat.le_trans (Nat.add_le_add_left lift _)
  rw [Nat.mul_add (hits U p S),← Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel k]
  exact Nat.le_of_eq (by grind)

theorem three_hits (hp : Leaf p) (ho : ∀ k n, U k n → Ordinary n)
    (few3 : ∀ n, edge U n → n=a ∨ n=b ∨ n=c) (S : List Nat) (le : ∀ q ∈ S, Leaf q) :
    2*hits U p S ≤ pairFee a p S + pairFee b p S + pairFee c p S := by
  induction S with
  | nil => simp [hits,count,pairFee]
  | cons q S ih =>
    specialize ih (fun r e => le r (List.mem_cons_of_mem _ e))
    have inc (e : Nat) : pairFee e p (q::S) = pairFee e p S + (if p*q=e then 2 else 0) := by
      simp [pairFee,List.filter_cons]; split <;> simp <;> omega
    rw [inc,inc,inc]
    by_cases h : triple U (p*q)
    · have ne : p ≠ q := by
        rintro rfl
        exact Nat.ne_of_gt hp.ordinary.1 ((ho 1 _ h.1).2.1 p (Nat.dvd_refl _))
      have f := few3 _ ⟨h,p,q,hp,le _ (by simp),ne,rfl⟩
      have e : hits U p (q::S) = hits U p S + 1 := by simp [hits,count,h]
      rw [e]
      split <;> split <;> split <;> omega
    rw [show hits U p (q::S) = hits U p S by simp [hits,count,h]]
    omega

def floorD (p : Nat) := if p=5 then 8 else if p=7 then 12 else if p=11 then 16 else 20

def premium (e : Nat) := if e=35 then 20 else if e=55 then 15 else 12

theorem pair_rate (ne : p ≠ q) :
    4*480 ≤ premium (q*p)*floorD p*floorD q := by
  have h : 12 ≤ premium (q*p) := by unfold premium; split <;> (try split) <;> decide
  unfold floorD
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (first | omega | subst_vars; decide)

theorem premium_sum (a b c : Nat) (ab : b ≠ a ∨ b=0)
    (ca : c ≠ a ∨ c=0) (cb : c ≠ b ∨ c=0) :
    premium a + premium b + premium c ≤ 47 := by
  unfold premium
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem as_bill (τ w : Nat → Nat) (X S : List Nat) :
    envelope τ w X S = bill τ (fun p R => 2*capacity w R p-τ p) X S := by
  induction X generalizing S <;> simp [envelope,bill, *,Nat.add_assoc]

/-- Compare the actual slot envelope against a single count computation.
All exceptions combined cost at most 47/480 of the full denominator. -/
theorem sparse_bill (ho : ∀ k n, U k n → Ordinary n) (nr : ∀ p, Leaf p → ¬repeated U p)
    (sm : few U) (nd : X.Nodup) (pr : ∀ p ∈ X, Leaf p) (v : valid τ X)
    (hd : ∀ p ∈ X, floorD p ≤ 2*p-τ p) :
    480*envelope τ (copies [1,3,6] U) X [] ≤
    480*bill τ (byCount (base τ)) X [] + 47*den τ X := by
  obtain ⟨a,b',c',hs⟩ := sm
  let b := if b'=a then 0 else b'
  let c := if c'=a ∨ c'=b then 0 else c'
  have list : ∀ n, edge U n → n=a ∨ n=b ∨ n=c := by
    intro n hn
    have := hs n hn
    unfold c b
    grind
  have budget := premium_sum a b c (by unfold b; split <;> simp [*])
    (by unfold c; split <;> grind) (by unfold c; split <;> grind)
  let F := fun p S => byCount (base τ) p S +
    (pairFee a p S + pairFee b p S + pairFee c p S)
  have est : envelope τ (copies [1,3,6] U) X [] ≤ bill τ F X [] := by
    rw [as_bill]
    apply bill_mono
    intro p hp R hr
    have l : ∀ q ∈ R, Leaf q := fun q hq => pr q ((hr q hq).resolve_left (by simp))
    exact Nat.le_trans (sparse_hinge (nr _ (pr p hp)) R)
      (Nat.add_le_add_left (three_hits (pr p hp) ho list R l) _)
  have pair (e : Nat) : 480*bill τ (pairFee e) X [] ≤ premium e*den τ X := by
    apply pair_bound nd pr v
    rintro p hp q hq ne rfl
    exact Nat.le_trans (pair_rate ne)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hd _ hp)) (hd _ hq))
  unfold F at est
  rw [bill_add,bill_add,bill_add] at est
  have s := Nat.mul_le_mul_right (den τ X) budget
  rw [Nat.add_mul,Nat.add_mul] at s
  have := pair a
  have := pair b
  have := pair c
  omega

end NDCSGeneral.Q3.DP
