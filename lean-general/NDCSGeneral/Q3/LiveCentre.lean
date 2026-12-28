import NDCSGeneral.Q3.SixRules

namespace NDCSGeneral.Q3.Forward
open Sieve Three

variable {s : Family} {b z r : Int} {q : Nat}

theorem literal_six (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (good : Good s b z) (hq : Leaf q) (l : 11 ≤ q) (bb : Tagged s b z 2 q) :
    ¬Slot s b r 6 q := by
  intro x
  apply no_large_star cov good hq l
  intro n d
  have gc : Nat.gcd q n = 1 := Atom.coprime ⟨hq.ordinary.1,hq.2⟩ d
  have a : ¬Tagged s b z 1 n := fun t => ac cl t.1 t.2.2.1 x ((Nat.gcd_comm n q).trans gc)
  have b' : ¬Tagged s b z 2 n := fun t => tagB_inter cl ns bb t gc
  have c : ¬Tagged s b z 3 n := fun t => b' (tagC_sub t)
  by_cases e : Tagged s b z 0 n <;> simp [mass4,copies,count,a,b',c,e]

theorem row_unique (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (good : Good s b z) (other : Good s b r) (hq : Leaf q) (l : 11 ≤ q)
    (a : Tagged s b z 2 q) (c : Tagged s b r 2 q) : z%3 = r%3 := by
  have h := a.2.resolve_right (literal_six cov cl ns good hq l a)
  have k := c.2.resolve_right (literal_six cov cl ns other hq l c)
  exact (h.2.2 (by decide)).symm.trans (k.2.2 (by decide))

def ActiveRow (s : Family) (b z : Int) :=
  (∃ t, Tagged s b z 1 t) ∧ ¬Tagged s b z 1 5 ∧
  Classified (Tagged s b z 1) ∧ Classified (Tagged s b z 2) ∧ Classified (Tagged s b z 3) ∧
  Classified (fun n => Tagged s b z 1 n ∨ Tagged s b z 3 n) ∧
  ∀ q, Leaf q → 11 ≤ q →
    ¬Through s b z q ∧ ¬Tagged s b z 3 q ∧
    (Tagged s b z 2 q → ¬Tagged s b z 1 q ∧ (∀ r, ¬Slot s b r 6 q) ∧
      ∀ r, Good s b r → Tagged s b r 2 q → z%3 = r%3)

def LiveCentre (s : Family) (b : Int) :=
  (∃ z, Good s b z) ∧ ∀ z, Good s b z → ActiveRow s b z

theorem centre_restrict (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (hb : Parity s b) (no : ¬AtFive s b) : LiveCentre s b := by
  refine ⟨good_exists s hb,?_⟩
  intro z good
  have g : Meet (fun n => Tagged s b z 1 n ∨ Tagged s b z 3 n) :=
    fun _ _ a c => tagAC_inter cl ns a c
  refine ⟨tagA_exists Three.triple_repeat cov cl ns good,fun h => no (tagA_five.mp h),
    alternatives (fun n m i j => g n m (.inl i) (.inl j)),
    alternatives (fun _ _ i j => tagB_inter cl ns i j),
    alternatives (fun n m i j => g n m (.inr i) (.inr j)),alternatives g,?_⟩
  intro q hq l
  refine ⟨no_large_star cov good hq l,fun c =>
    Nat.not_lt_of_ge l (common cov cl ns good hq (.inr c) (tagC_sub c)),?_⟩
  intro x
  exact ⟨fun a => Nat.not_lt_of_ge l (common cov cl ns good hq (.inl a) x),
    fun _ => literal_six cov cl ns good hq l x,
    fun _ y => row_unique cov cl ns good y hq l x⟩

end NDCSGeneral.Q3.Forward
