import NDCSGeneral.Q3.LiveCentre
import NDCSGeneral.Q3.TightPure

namespace NDCSGeneral.Q3.Seven

structure RemainingP6 : Prop where
  centre : ∀ s, Clean s → NoSix s → ∀ b, Parity s b → ¬AtFive s b →
    Forward.LiveCentre s b → ¬Covers s
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → TightPure s b → ¬Covers s

theorem remaining (h : RemainingP6) : Grid.RemainingP6 := by
  constructor
  · intro s cov cl ns b hb
    apply Classical.byContradiction
    intro no
    exact h.centre s cl ns b hb no (Forward.centre_restrict cov cl ns hb no) cov
  intro s cl ns b core ne eq live cov
  exact h.pure s cl ns b core ne eq live (tighten cov cl core ne live) cov

theorem p6_reduced (h : RemainingP6) : P6 := Grid.p6_reduced (remaining h)

theorem q3_reduced (h : RemainingP6) (i : Inputs) : Target :=
  q3_of_inputs (p6_reduced h) Three.triple_repeat i

end NDCSGeneral.Q3.Seven
