import NDCSGeneral.Q3.CellDone

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

theorem front_positive : 0 < total := den_pos (valid_schedule _ _)

theorem checked_cells {s : Family} {b : Int} (cov : Covers s) (cl : Clean s)
    (hb : Parity s b) (h : AtFive s b) : Paid s b :=
  paid (tab_upper cells_done.1 six_cap).2 cov cl hb h

theorem tab_contradiction {m n : Nat} {F G : Nat → Test} {g : Nat → Nat → Nat}
    (l : m*due ≤ weight*tab F) (r : n*due ≤ weight*tab G)
    (hi : tab F + tab G ≤ tab (byCount g)) {c : Nat}
    (z : weight*tab (byCount g) ≤ total*c) (lt : c < (m+n)*(weight-rest)) : False := by
  have a := Nat.add_le_add l r
  rw [←Nat.add_mul,←Nat.mul_add,due,Nat.mul_left_comm] at a
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt front_positive)
    (Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left weight hi) z))

variable {s : Family} {b r z : Int}

theorem no_loss (pay : Paid s b) (ne : r%3 ≠ z%3) (l : width s b r = 3)
    (w : width s b z = 3) : Short s b r 1 ∨ Short s b z 1 := by
  apply Classical.byContradiction
  intro no
  exact tab_contradiction (pay_three pay l) (pay_three pay w)
    (six_rows ne (fun e => no (.inl e)) (fun e => no (.inr e)))
    (tab_upper cells_done.1 six_cap).1 rest_margin.1

theorem one_loss (pay : Paid s b) (cl : Clean s) (h : AtFive s b) (hr : Row s r)
    (ne : r%3 ≠ z%3) (l : width s b r = 2) (w : width s b z = 3) : Short s b z 4 := by
  apply Classical.byContradiction
  intro nz
  exact tab_contradiction (pay_two pay (Nat.le_of_eq l.symm)) (pay_three pay w)
    (five_rows cl h hr l ne nz) (tab_upper cells_done.2 five_cap).1 rest_margin.2

end NDCSGeneral.Q3.Cells
