import NDCSGeneral.Q3.Reduction
import NDCSGeneral.Q3.TripleDone
import NDCSGeneral.Q3.RankResult

namespace NDCSGeneral.Q3.Cells

/-- The three remaining fields on the P(6) route after the deletion bound. -/
structure RemainingP6 : Prop where
  centre : ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b → AtFive s b
  split : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → ¬ Covers s
  together : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 = s.a 30 % 3 → ¬ Covers s

theorem p6_reduced (h : RemainingP6) : P6 :=
  p6_of_inputs ⟨h.centre,deletions,h.split,h.together⟩

theorem q3_reduced (h : RemainingP6) (i : Inputs) : Target :=
  q3_of_inputs (p6_reduced h) Three.triple_repeat i

end NDCSGeneral.Q3.Cells
