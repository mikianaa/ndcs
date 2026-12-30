import NDCSGeneral.Q3.Pass10
import NDCSGeneral.Q3.RefinedBoard
import NDCSGeneral.Q3.ClearPlus
import NDCSGeneral.Q3.SevenList

namespace NDCSGeneral.Q3.Eleven
open Forward Nine Ten Grid

theorem residual {r u v x y z t : Vec} (h : Pending r u v x y z t) :
    r = ⟨2,4,6,6⟩ ∧ Leftover eliminated u v x y z t :=
  shrink cleared eliminated_ok h

structure RemainingP6 : Prop where
  centre : ∀ s, Clean s → NoSix s → ∀ b, Parity s b → ¬AtFive s b →
    Forward.LiveCentre s b → Nine.Focus s b → ¬Covers s
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → Seven.TightPure s b → Eight.Restricted s b → Dense.Necessary s b →
    Frontier s b → Refinement s b → TightBoard s b eliminated →
    (∃ u v x y z t, (u,v,x) ∉ exhausted ∧ Leftover eliminated u v x y z t) → ¬Covers s

structure RemainingQ : Prop where
  packing : ∀ s b, LocalData s b → Covers s → ∃ p, Pair s b p
  seven : ∀ s b, LocalData s b → Pair s b 7 → Nine.SevenData s b →
    SevenBarrier s b → FiniteSeven s b → ¬Covers s
  empty : ∀ s b r, LastRow s b r → s.a 15 % 3 = s.a 30 % 3 → ¬HasC s b r → ¬Covers s

theorem remaining (h : RemainingP6) : Ten.RemainingP6 := by
  refine ⟨h.centre,?_⟩
  rintro s cl ns b core ne eq live t g dense z f ⟨r,u,v,x,y,l,w,k⟩
  exact h.pure s cl ns b core ne eq live t g dense z f (tighter eliminated_ok f)
    ⟨u,v,x,y,l,w,still_open (residual k).2.1,(residual k).2⟩

theorem inputs (h : RemainingQ) : Ten.RemainingQ :=
  ⟨h.packing,fun s b loc pair d cov =>
    h.seven s b loc pair d (barrier loc pair cov) (finite_seven loc pair cov) cov,h.empty⟩

theorem q3_reduced (h : RemainingP6) (i : RemainingQ) : Target :=
  Ten.q3_reduced (remaining h) (inputs i)

theorem finite_reduced {α : Type} [Membership Nat α] (h : RemainingP6) (i : RemainingQ)
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  Nine.finite_cover (q3_reduced h i) D a finite gt sq cov

end NDCSGeneral.Q3.Eleven
