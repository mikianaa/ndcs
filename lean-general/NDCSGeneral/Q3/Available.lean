import NDCSGeneral.Q3.Denied0
import NDCSGeneral.Q3.Denied1
import NDCSGeneral.Q3.Denied2
import NDCSGeneral.Q3.Denied3
import NDCSGeneral.Q3.Denied4
import NDCSGeneral.Q3.Denied5
import NDCSGeneral.Q3.Denied6
import NDCSGeneral.Q3.Denied7
import NDCSGeneral.Q3.Denied8
import NDCSGeneral.Q3.Denied9
import NDCSGeneral.Q3.Denied10

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000

theorem neither {P : Prop} [Decidable P] {a b : List Vec} {v : Vec}
    (yes : P → v ∉ a) (no : v ∉ b) : v ∉ (if P then a else b) := by
  by_cases h : P
  · rw [if_pos h]; exact yes h
  rw [if_neg h]; exact no

theorem available {r u v x : Vec} (h : Branch r u v x) : v ∉ blocked r u x := by
  unfold blocked
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611351234 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611351243 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611351333 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352134 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352143 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352224 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352233 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352242 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352323 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352332 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611352422 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353133 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353223 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353232 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353313 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353322 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353331 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353412 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611353421 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611354222 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611354312 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611354321 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611354411 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611355311 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611441144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246611443511 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246612341135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246612341144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246612341153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246612343511 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246613331135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246613331153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246621341135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246621341144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246621341153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246621343511 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246622241135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246622241144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246622241153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246622243511 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246622331135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246623231135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246623231153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246624221135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246624221144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246624221153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246631331135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246632231135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246632231153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246633131135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246633131153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246633221135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246634121135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246634121144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246634121153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111234 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111243 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635111333 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635112134 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635112143 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635112224 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246635112242 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246642221135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246643121135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246643121153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246644111135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246644111144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246644111153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246653111135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied246653111153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336611351135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336611351144 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336611351153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336611353511 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336611355311 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336634121135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336635111135 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336635111153 h
  apply neither
  · rintro ⟨rfl,rfl,rfl⟩; exact denied336644111135 h
  exact List.not_mem_nil

end NDCSGeneral.Q3.Ten
