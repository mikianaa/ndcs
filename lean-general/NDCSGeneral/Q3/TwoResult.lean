import NDCSGeneral.Q3.TwoPrefix

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r z : Int} {a c : Nat}

theorem two_margin : twoPrice+(cost6-firstCost) < 5*(weight-rest) := by decide +kernel

theorem two_late (h : Layout s b r z) :
    weight*mass schedule early.reverse (bill schedule (bothRows s b r z) late) ≤
      den schedule early*den schedule late*(cost6-firstCost) := by
  apply Nat.le_trans _ suffix_price
  apply Nat.mul_le_mul_left
  apply mono
  intro S _
  apply bill_mono
  exact fun p m R _ => paired_late h ⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩ R

theorem two_due (pay : Paid s b) (e : Residual s b r z) :
    5*due ≤ weight * tab (bothRows s b r z) := by
  have a := pay_two pay (Nat.le_of_eq e.1.symm)
  have l := pay_three pay e.2.1
  rw [show bothRows s b r z = fun p S => row s b r 1 p S + row s b z 2 p S by rfl,tab_plus,Nat.mul_add]
  rw [show 5 = 2+3 by decide,Nat.add_mul]; exact Nat.add_le_add a l

theorem point_unique (pay : Paid s b) (cl : Clean s) (h : AtFive s b) (hr : Row s r)
    (ne : r%3 ≠ z%3) (e : Residual s b r z) (ha : Point s b z a) (hc : Point s b z c) :
    a = c := by
  apply Classical.byContradiction
  intro ac
  have l : Layout s b r z := ⟨ne,no_extras cl h hr e.1,e.2.2.1⟩
  exact due_false (two_due pay e) (glue_front (two_early l cl ha hc ac) (two_late l)) two_margin

def Long (s : Family) (b z : Int) :=
  width s b z = 3 ∧ ¬Short s b z 1 ∧ Short s b z 4 ∧
    ∀ a c, Point s b z a → Point s b z c → a = c

theorem long_row (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (hr : Row s r) (hz : Row s z) (ne : r%3 ≠ z%3) (no : ¬Losses s b r z) :
    width s b r = 2 ∧ Long s b z ∨ width s b z = 2 ∧ Long s b r := by
  have pay := checked_cells cov cl hb h
  rcases residual cov cl hb h hr hz ne no with e|e
  · exact .inl ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,fun _ _ => point_unique pay cl h hr ne e⟩
  exact .inr ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,fun _ _ => point_unique pay cl h hz (Ne.symm ne) e⟩

def RankTest (k : Nat) :=
  ∀ s b z, Clean s → Paid s b → Long s b z → ¬Short s b z (k-1) → ¬Short s b z k

theorem short_cases (k2 : RankTest 2) (k3 : RankTest 3) (k4 : RankTest 4)
    (cl : Clean s) (pay : Paid s b) (l : Long s b z) : False :=
  k4 s b z cl pay l (k3 s b z cl pay l (k2 s b z cl pay l l.2.1)) l.2.2.1

theorem deletions_of_ranks (k2 : RankTest 2) (k3 : RankTest 3) (k4 : RankTest 4) :
    ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b → AtFive s b → AllLosses s b := by
  intro s cov cl _ b hb h r z hr hz ne
  apply Classical.byContradiction
  intro no
  have pay := checked_cells cov cl hb h
  rcases long_row cov cl hb h hr hz ne no with e|e
  · exact short_cases k2 k3 k4 cl pay e.2
  exact short_cases k2 k3 k4 cl pay e.2

end NDCSGeneral.Q3.Cells
