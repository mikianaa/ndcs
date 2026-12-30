import NDCSGeneral.Q3.PureLater
import NDCSGeneral.Q3.PureLate

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem pending_blank {r : Vec} (m : r ∈ pending) : LateBlank r := by
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (late_blank_price late2466)
  · exact (late_blank_price late3366)
  · exact (late_blank_price late3456)
  · exact lperm0132 ⟨3,4,6,5⟩ (late_blank_price late3456)
  · exact (late_blank_price late3466)
  · exact (late_blank_price late3555)
  · exact (late_blank_price late3566)
  · exact lperm1023 ⟨4,2,6,6⟩ (late_blank_price late2466)
  · exact lperm1023 ⟨4,3,5,6⟩ (late_blank_price late3456)
  · exact lperm1032 ⟨4,3,6,5⟩ (late_blank_price late3456)
  · exact lperm1023 ⟨4,3,6,6⟩ (late_blank_price late3466)
  · exact (late_blank_price late4446)
  · exact (late_blank_price late4455)
  · exact (late_blank_price late4456)
  · exact lperm0132 ⟨4,4,6,4⟩ (late_blank_price late4446)
  · exact lperm0132 ⟨4,4,6,5⟩ (late_blank_price late4456)
  · exact (late_blank_price late4466)
  · exact (late_blank_price late4545)
  · exact lperm0132 ⟨4,5,5,4⟩ (late_blank_price late4545)
  · exact (late_blank_price late4555)
  · exact (late_blank_price late4556)
  · exact lperm0132 ⟨4,5,6,5⟩ (late_blank_price late4556)
  · exact lperm2301 ⟨4,6,4,4⟩ (late_blank_price late4446)
  · exact lperm1023 ⟨5,3,5,5⟩ (late_blank_price late3555)
  · exact lperm1023 ⟨5,3,6,6⟩ (late_blank_price late3566)
  · exact lperm1023 ⟨5,4,4,5⟩ (late_blank_price late4545)
  · exact lperm1032 ⟨5,4,5,4⟩ (late_blank_price late4545)
  · exact lperm1023 ⟨5,4,5,5⟩ (late_blank_price late4555)
  · exact lperm1023 ⟨5,4,5,6⟩ (late_blank_price late4556)
  · exact lperm1032 ⟨5,4,6,5⟩ (late_blank_price late4556)
  · exact lperm2301 ⟨5,5,3,5⟩ (late_blank_price late3555)
  · exact lperm2301 ⟨5,5,4,4⟩ (late_blank_price late4455)
  · exact lperm2301 ⟨5,5,4,5⟩ (late_blank_price late4555)
  · exact lperm3201 ⟨5,5,5,3⟩ (late_blank_price late3555)
  · exact lperm3201 ⟨5,5,5,4⟩ (late_blank_price late4555)
  · exact lperm2301 ⟨5,6,3,4⟩ (late_blank_price late3456)
  · exact lperm3201 ⟨5,6,4,3⟩ (late_blank_price late3456)
  · exact lperm2301 ⟨5,6,4,4⟩ (late_blank_price late4456)
  · exact lperm2301 ⟨5,6,4,5⟩ (late_blank_price late4556)
  · exact lperm3201 ⟨5,6,5,4⟩ (late_blank_price late4556)
  · exact lperm2310 ⟨6,4,4,4⟩ (late_blank_price late4446)
  · exact lperm2310 ⟨6,5,3,4⟩ (late_blank_price late3456)
  · exact lperm3210 ⟨6,5,4,3⟩ (late_blank_price late3456)
  · exact lperm2310 ⟨6,5,4,4⟩ (late_blank_price late4456)
  · exact lperm2310 ⟨6,5,4,5⟩ (late_blank_price late4556)
  · exact lperm3210 ⟨6,5,5,4⟩ (late_blank_price late4556)
  · exact lperm2301 ⟨6,6,2,4⟩ (late_blank_price late2466)
  · exact lperm2301 ⟨6,6,3,3⟩ (late_blank_price late3366)
  · exact lperm2301 ⟨6,6,3,4⟩ (late_blank_price late3466)
  · exact lperm2301 ⟨6,6,3,5⟩ (late_blank_price late3566)
  · exact lperm3201 ⟨6,6,4,2⟩ (late_blank_price late2466)
  · exact lperm3201 ⟨6,6,4,3⟩ (late_blank_price late3466)
  · exact lperm2301 ⟨6,6,4,4⟩ (late_blank_price late4466)
  · exact lperm3201 ⟨6,6,5,3⟩ (late_blank_price late3566)

end NDCSGeneral.Q3.Grid
