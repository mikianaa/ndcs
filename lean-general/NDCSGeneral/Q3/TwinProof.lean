import NDCSGeneral.Q3.FiveFast

namespace NDCSGeneral.Q3.Three
open DP

set_option maxHeartbeats 5000000

theorem peak36 (p j : Nat) : ceiling5 3 6 38 62 four p j = fast36 (four p) (2^j) := by
  have a := le_fourMax (fun x => fourMax (pointScore 3 6 38 62 four p j x)) (show 0 ≤ 3 by decide)
  have b := le_fourMax (fun x => fourMax (pointScore 3 6 38 62 four p j x)) (show 3 ≤ 3 by decide)
  apply Nat.le_antisymm
  · apply fourMax_le
    intro x hx
    apply fourMax_le
    intro y hy
    clear a b
    rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [pointScore,fast36,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] <;> (repeat' split) <;> omega
  have e := Nat.le_trans (le_fourMax _ (show 0 ≤ 3 by decide)) a
  have f := Nat.le_trans (le_fourMax _ (show 3 ≤ 3 by decide)) a
  have g := Nat.le_trans (le_fourMax _ (show 3 ≤ 3 by decide)) b
  change pointScore _ _ _ _ _ _ _ _ _ ≤ ceiling5 _ _ _ _ _ _ _ at e f g
  simp only [pointScore] at e f g
  unfold fast36
  split <;> first | split <;> omega | omega

theorem peak45 (p j : Nat) : ceiling5 4 5 46 54 four p j = fast45 (four p) (2^j) := by
  have a := le_fourMax (fun x => fourMax (pointScore 4 5 46 54 four p j x)) (show 0 ≤ 3 by decide)
  have b := le_fourMax (fun x => fourMax (pointScore 4 5 46 54 four p j x)) (show 3 ≤ 3 by decide)
  apply Nat.le_antisymm
  · apply fourMax_le
    intro x hx
    apply fourMax_le
    intro y hy
    clear a b
    rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [pointScore,fast45,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] <;> (repeat' split) <;> omega
  have e := Nat.le_trans (le_fourMax _ (show 0 ≤ 3 by decide)) a
  have f := Nat.le_trans (le_fourMax _ (show 3 ≤ 3 by decide)) a
  have g := Nat.le_trans (le_fourMax _ (show 3 ≤ 3 by decide)) b
  change pointScore _ _ _ _ _ _ _ _ _ ≤ ceiling5 _ _ _ _ _ _ _ at e f g
  simp only [pointScore] at e f g
  unfold fast45
  split <;> first | split <;> omega | omega

end NDCSGeneral.Q3.Three
