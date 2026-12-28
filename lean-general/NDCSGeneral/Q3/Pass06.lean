import NDCSGeneral.Q3.PureResult
import NDCSGeneral.Q3.Together

namespace NDCSGeneral.Q3.Grid

structure RemainingP6 : Prop where
  centre : ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b → AtFive s b
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 → LivePure s b → ¬ Covers s

theorem remaining (h : RemainingP6) : Cells.RemainingP6 := by
  refine ⟨h.centre,?_,together⟩
  intro s cl ns b core ne cov
  by_cases e : s.a 15%5 = s.a 30%5
  · exact h.pure s cl ns b core ne e (pure_result cov cl core ne e) cov
  exact split_mixed s cl b core ne e cov

theorem p6_reduced (h : RemainingP6) : P6 := Cells.p6_reduced (remaining h)

theorem q3_reduced (h : RemainingP6) (i : Inputs) : Target :=
  q3_of_inputs (p6_reduced h) Three.triple_repeat i

end NDCSGeneral.Q3.Grid
