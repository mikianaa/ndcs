import NDCSGeneral.Q3.PackingRows
import NDCSGeneral.Q3.ExtraClosed
namespace NDCSGeneral.Q3.Thirteen
open Forward Nine Ten Grid Eleven Twelve

structure LastPure : Prop where
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → Seven.TightPure s b → Eight.Restricted s b → Dense.Necessary s b →
    Frontier s b → Refinement s b → TightBoard s b settled13 →
    (∃ u v x y z t, (u,v,x) ∉ gone13 ∧ Leftover settled13 u v x y z t) → ¬Covers s

theorem bridge (h : LastPure) : Twelve.LastP6 := by
  constructor
  · exact fun s cl ns b _ _ _ _ sel => centre s cl ns b sel
  rintro s cl ns b core ne eq live t g dense z f _ ⟨u,v,x,y,l,w,_,k⟩
  exact h.pure s cl ns b core ne eq live t g dense z f (tighter settled_ok f)
    ⟨u,v,x,y,l,w,open_only k.1,(shrink cleared settled_ok k.1).2⟩

theorem pack_proved : Twelve.LastQ := ⟨packing⟩

theorem reduced (h : LastPure) : Target := Twelve.reduced (bridge h) pack_proved

theorem finite {α : Type} [Membership Nat α] (h : LastPure)
    (D : α) (a : Nat → Int) (finite : ∃ L : List Nat, ∀ d ∈ D, d ∈ L)
    (gt : ∀ d ∈ D, 1 < d) (sq : ∀ d ∈ D, ∀ k : Nat, k*k ∣ d → k=1)
    (cov : ∀ x : Int, ∃ d ∈ D, x % (d : Int) = a d % (d : Int)) :
    ∃ d ∈ D, ∃ e ∈ D, d ≠ e ∧ (Nat.gcd d e = 2 ∨ Nat.gcd d e = 3) ∧
      ∃ x : Int, x % (d : Int) = a d % (d : Int) ∧ x % (e : Int) = a e % (e : Int) :=
  Nine.finite_cover (reduced h) D a finite gt sq cov
theorem indexed_reduced {n : Nat} (h : LastPure) (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i k, k*k ∣ d i → k=1)
    (cov : ∀ x : Int, ∃ i, x % (d i : Int) = a i % (d i : Int)) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, x % (d i : Int) = a i % (d i : Int) ∧ x % (d j : Int) = a j % (d j : Int) :=
  indexed (reduced h) d a distinct gt sq cov

end NDCSGeneral.Q3.Thirteen
