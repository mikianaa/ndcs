import NDCSGeneral.Q3.OffFive
import NDCSGeneral.Q3.RangeClosed

namespace NDCSGeneral.Q3.Twelve
open Forward Nine Ten Grid Eleven

structure LastP6 : Prop where
  centre : ∀ s, Clean s → NoSix s → ∀ b, Parity s b → ¬AtFive s b →
    Forward.LiveCentre s b → Nine.Focus s b → Central s b → ¬Covers s
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → Seven.TightPure s b → Eight.Restricted s b → Dense.Necessary s b →
    Frontier s b → Refinement s b → TightBoard s b resolved →
    (∃ u v x y z t, (u,v,x) ∉ gone ∧ Leftover resolved u v x y z t) → ¬Covers s

structure LastQ : Prop where
  packing : ∀ s b, LocalData s b → OffFive s b → Covers s → ∃ p, Pair s b p

theorem p6_bridge (h : LastP6) : Eleven.RemainingP6 := by
  constructor
  · exact fun s cl ns b hb no l f cov =>
      h.centre s cl ns b hb no l f (central cov cl ns no f hb) cov
  rintro s cl ns b core ne eq live t g dense z f _ ⟨u,v,x,y,l,w,_,k⟩
  exact h.pure s cl ns b core ne eq live t g dense z f (tighter resolved_ok f)
    ⟨u,v,x,y,l,w,open_only k.1,(shrink cleared resolved_ok k.1).2⟩

theorem pack_bridge (i : LastQ) : Twelve.RemainingQ := by
  constructor
  intro s b l cov
  apply Classical.byContradiction
  intro no
  exact no (i.packing s b l (off_five l.clean (pack_free l cov no)) cov)

theorem reduced (h : LastP6) (i : LastQ) : Target :=
  Twelve.q3_reduced (p6_bridge h) (pack_bridge i)

theorem finite {α : Type} [Membership Nat α] (h : LastP6) (i : LastQ)
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  Nine.finite_cover (reduced h i) D a finite gt sq cov
theorem indexed_reduced {n : Nat} (h : LastP6) (l : LastQ) (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i k, k*k ∣ d i → k=1)
    (cov : ∀ x : Int, ∃ i, x % (d i : Int) = a i % (d i : Int)) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, x % (d i : Int) = a i % (d i : Int) ∧ x % (d j : Int) = a j % (d j : Int) :=
  indexed (reduced h l) d a distinct gt sq cov

end NDCSGeneral.Q3.Twelve
