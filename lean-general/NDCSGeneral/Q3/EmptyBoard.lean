import NDCSGeneral.Q3.CostCases
import NDCSGeneral.Q3.CheckedCosts

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxHeartbeats 3000000
variable {s : Family} {b r : Int} {k h : Nat} {e : Bool}

theorem ordered_grades (a : Grade s b r e k) (c : Grade s b r (!e) h) (le : k ≤ h) :
    ShortBill s b r := by
  have := a.min
  have := c.max
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl|rfl
  · rcases (show h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact short_twin a c (by decide) (by decide) provedA220 provedB220 (by decide)
    · exact short_twin a c (by decide) (by decide) provedA230 provedB320 (by decide)
    · exact short_twin a c (by decide) (by decide) provedA240 provedB420 (by decide)
    · exact short_twin a c (by decide) (by decide) provedA250 provedB520 (by decide)
    exact short_solo a c (by decide) (by decide : 5 ≤ 5) provedC226 (by decide)
  · rcases (show h=2 ∨ h=3 ∨ 4 ≤ h by omega) with rfl|rfl|u
    · exact short_twin a c (by decide) (by decide) provedA330 provedB330 (by decide)
    · exact short_twin a c (by decide) (by decide) provedA340 provedB430 (by decide)
    exact short_solo a c (by decide) u provedC335 (by decide)
  · rcases (show h=3 ∨ 4 ≤ h by omega) with rfl|u
    · exact short_twin a c (by decide) (by decide) provedA440 provedB440 (by decide)
    exact short_solo a c (by decide) u provedC445 (by decide)
  · exact short_solo a c (by decide) le provedC555 (by decide)
  have : h=5 := by omega
  subst h
  exact short_bill (fun _ hp _ ps => wide_bound a.tall c.tall hp ps) (provedD060 [] (by decide)) (by decide)

theorem all_grades (l : LastRow s b r) (none : ¬HasC s b r) : ShortBill s b r := by
  obtain ⟨k,a⟩ := classify_low l none false
  obtain ⟨h,c⟩ := classify_low l none true
  rcases Nat.le_total k h with u|u
  · exact ordered_grades a c u
  exact ordered_grades c a u

end NDCSGeneral.Q3.Twelve
