import NDCSGeneral.Q3.EmptyCapacity
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxHeartbeats 3000000

def ShortBill (s : Family) (b r : Int) :=
  weight*bill schedule (pivotCost s b r) early [] ≤ den schedule early*(3720*10^33)

variable {s : Family} {b r : Int} {k h j x y : Nat} {e : Bool}

theorem bill_early {f g : Nat → Test} (h : ∀ p, Leaf p → ∀ S, (∀ i ∈ S, Leaf i) → f p S ≤ g p S) :
    bill schedule f early [] ≤ bill schedule g early [] := by
  have px : ∀ p ∈ early, Leaf p := fun _ m => (usable_strip (by decide) m).1
  apply bill_mono
  intro p m S u
  exact h p (px p m) S (fun i v => px i ((u i v).resolve_left (by simp)))

theorem short_bill {f : Nat → Test} (h : ∀ p, Leaf p → ∀ S, (∀ i ∈ S, Leaf i) →
    pivotCost s b r p S ≤ f p S) (a : weight*bill schedule f early [] ≤ den schedule early*(x*10^33))
    (lt : x ≤ 3720) : ShortBill s b r :=
  Nat.le_trans (Nat.mul_le_mul_left _ (bill_early h))
    (Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lt)))

theorem short_solo (a : Grade s b r e k) (c : Grade s b r (!e) h) (l : k < 5)
    (u : j ≤ h) (z : BoundCost (k+1) (.solo k j) x) (lt : x ≤ 3720) : ShortBill s b r := by
  obtain ⟨D,d⟩ := a.short l
  have t : Tall (lower s b r (!e)) j := fun _ _ hp v m => c.tall _ _ hp v (by omega)
  exact short_bill (fun _ hp _ ps => solo_bound d a.tall t hp ps) (z D d.size) lt

theorem short_twin (a : Grade s b r e k) (c : Grade s b r (!e) h) (l : k < 5) (u : h < 5)
    (z : BoundCost (k+1) (.twin h true) x) (t : BoundCost (h+1) (.twin k false) y)
    (lt : x+y ≤ 7440) : ShortBill s b r := by
  obtain ⟨D,d⟩ := a.short l
  obtain ⟨F,f⟩ := c.short u
  have bnd := bill_early (f := fun p S => pivotCost s b r p S + pivotCost s b r p S)
    (g := fun p S => payCost D (.twin h true) p S + payCost F (.twin k false) p S)
    (fun _ hp _ ps => twin_bound d f a.tall c.tall hp ps)
  rw [bill_add,bill_add] at bnd
  have g := Nat.mul_le_mul_left weight bnd
  rw [Nat.mul_add,Nat.mul_add weight] at g
  have y' := Nat.add_le_add (z D d.size) (t F f.size)
  rw [←Nat.mul_add (den schedule early),←Nat.add_mul] at y'
  have := Nat.le_trans g (Nat.le_trans y' (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ lt)))
  unfold ShortBill
  omega

end NDCSGeneral.Q3.Twelve
