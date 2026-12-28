import NDCSGeneral.Q3.ForwardStar
import NDCSGeneral.Q3.Reduction

namespace NDCSGeneral.Q3.Nine
open Sieve Three Forward

variable {s : Family} {b r : Int} {p : Nat}

/-- The literal odd source on the row of 3p controls both ternary tags.
The even 6p source need only be on the chosen parity. -/
theorem pair_through (cl : Clean s) (h : Pair s b p) :
    Through s b (s.a (3*p)) p := by
  let z := s.a (3*p)
  have odd : Slot s b z 3 p := ⟨h.2.1,by intro h; omega,fun _ => rfl⟩
  intro n d
  have gc : Nat.gcd p n = 1 := Atom.coprime ⟨h.1.ordinary.1,h.1.2⟩ d
  have a : ¬Tagged s b z 1 n := fun t => d (h.through cl t.1 t.2.2.1)
  have g : ¬Tagged s b z 2 n := fun t =>
    t.2.elim (fun k => bb cl h.1.ordinary odd k gc) (fun k => bc cl h.1.ordinary odd k gc)
  have c : ¬Tagged s b z 3 n := fun t => g (tagC_sub t)
  change mass4 s b z n ≤ 1
  by_cases e : Tagged s b z 0 n <;> simp [mass4,copies,count,a,g,c,e]

theorem pair_good (loc : LocalData s b) (h : Pair s b p) :
    Good s b (s.a (3*p)) := by
  have := h.1.1
  refine ⟨loc.parity,ternary_row loc.clean h.2.1 (by omega) (Nat.dvd_mul_right ..),?_⟩
  intro g
  exact loc.no6 g.1 (g.2.1 (by decide))

theorem large (s : Family) (b : Int) (p : Nat) (loc : LocalData s b)
    (h : Pair s b p) (l : 11 ≤ p) : ¬Covers s :=
  fun cov => no_large_star cov (pair_good loc h) h.1 l (pair_through loc.clean h)

end NDCSGeneral.Q3.Nine
