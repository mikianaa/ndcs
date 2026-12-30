import NDCSGeneral.Q3.CellSuffix

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r z : Int} {q : Nat}

theorem seven_list : strip 5 2 = [7] := by
  rw [strip_segment (by decide)]
  decide +kernel

theorem leaf_seven : Leaf 7 := by
  have h := strip_mem.mp (show 7 ∈ strip 5 2 by rw [seven_list]; simp)
  exact ⟨h.2.2.1,h.2.2.2.2⟩

theorem early_bound (cl : Clean s) (hq : Leaf q) (e : Extra s b r q) :
    weight*bill schedule (row s b r 2) early [] ≤ den schedule early*(268*10^34) := by
  let X := strip 7 4089
  have px : ∀ i ∈ X, Leaf i ∧ i > 7 := fun _ m =>
    ⟨⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩,(strip_mem.mp m).1⟩
  have nd : (past []).Nodup := by decide
  have pr : ∀ i ∈ past [], Leaf i := by simp [past,leaf_seven]
  have ds : ∀ i ∈ X, i ∉ past [] := fun i m => by simp [past,Nat.ne_of_gt (px i m).2]
  have bd := one_prefix cl hq e nd pr (strip_nd 7 4089) px ds initial
  rw [den,Nat.one_mul] at bd
  have head := row_charge cl hq e (S := []) (by simp) (by simp) leaf_seven
  have mid : 7 ∉ X := fun m => Nat.lt_irrefl _ (px 7 m).2
  have ok : (meter X (start weight lastBin)).1 ≤ 181*10^35 ∧
      (meter X (start weight lastBin)).2 ≤ 10*weight := by
    unfold X
    rw [strip_segment (by decide)]
    exact meter_ok
  have a : weight*row s b r 2 7 [] + ((meter X (start weight lastBin)).1 +
      credit q X (meter X (start weight lastBin)).2) ≤ 12*(268*10^34) := by
    rw [show charged 7 q [] = 4 by simp [charged,show schedule 7 = 2 by decide]] at head
    unfold credit
    by_cases eq : 7=q
    · subst q
      rw [if_neg mid]
      simp only [if_true,List.length_nil,Nat.pow_zero] at head
      have := Nat.mul_le_mul_left weight head
      unfold weight at *
      omega
    rw [if_neg eq] at head
    have := Nat.mul_le_mul_left weight head
    unfold weight at *
    split <;> omega
  have ex : early = 7::X := by
    change strip 5 (2+4089) = _
    rw [strip_add,seven_list]; rfl
  rw [ex,den,show 2*7-schedule 7 = 12 by decide]
  have ee := bill_step (P := []) (τ := schedule) (p := 7) (X := X) (row s b r 2)
  rw [mass,mass] at ee
  rw [ee,Nat.mul_add,Nat.mul_left_comm weight]
  apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) bd)
  rw [←Nat.mul_add,Nat.mul_comm 12,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ a

theorem join_front : early++late = front := (strip_add 5 4091 258048).symm

theorem glue_front {g : Nat → Test} {u z : Nat}
    (a : weight*bill schedule g early [] ≤ den schedule early*u)
    (c : weight*mass schedule early.reverse (bill schedule g late) ≤ den schedule early*den schedule late*z) :
    weight*tab g ≤ total*(u+z) := by
  have t := invoice_join (X := early) (Y := late) a c
  rw [join_front] at t
  exact t

theorem single_margin :
    268*10^34+(cost6-firstCost+3*10^33) < 3*(weight-rest) := by decide +kernel

theorem due_false {m Z : Nat} {F : Nat → Test} (h : m*due ≤ weight*tab F)
    (g : weight*tab F ≤ total*Z) (lt : Z < m*(weight-rest)) : False := by
  rw [due,Nat.mul_left_comm] at h
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt front_positive) (Nat.le_trans h g)

theorem singleton_excluded (cl : Clean s) (pay : Paid s b) (w : width s b r = 3) :
    ¬Short s b r 1 := by
  intro m
  obtain ⟨q,hq,e⟩ := short_one.mp m
  have t := pay_three pay w
  have z := glue_front (early_bound cl hq e) (suffix_bound cl hq e)
  exact due_false t z single_margin

def Residual (s : Family) (b r z : Int) :=
  width s b r = 2 ∧ width s b z = 3 ∧ ¬Short s b z 1 ∧ Short s b z 4

theorem residual (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (hr : Row s r) (hz : Row s z) (ne : r%3 ≠ z%3) (no : ¬Losses s b r z) :
    Residual s b r z ∨ Residual s b z r := by
  obtain ⟨ge,eq⟩ := deletion_test h hr hz ne
  have bad := mt eq.mp no
  have := width_eq h hr
  have := width_eq h hz
  have pay := checked_cells cov cl hb h
  rcases (show width s b r = 2 ∧ width s b z = 3 ∨ width s b z = 2 ∧ width s b r = 3 ∨
    width s b r = 3 ∧ width s b z = 3 by omega) with ⟨l,w⟩|⟨l,w⟩|⟨l,w⟩
  · exact .inl ⟨l,w,singleton_excluded cl pay w,one_loss pay cl h hr ne l w⟩
  · exact .inr ⟨l,w,singleton_excluded cl pay w,one_loss pay cl h hz (Ne.symm ne) l w⟩
  exact False.elim ((no_loss pay ne l w).elim (singleton_excluded cl pay l) (singleton_excluded cl pay w))

end NDCSGeneral.Q3.Cells
