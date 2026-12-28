import NDCSGeneral.Q3.GridGlue
import NDCSGeneral.Q3.GridUnit40
import NDCSGeneral.Q3.GridUnit41
import NDCSGeneral.Q3.GridUnit42

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
theorem sum4 : gather true ⟨6,6,2,6⟩ ⟨90,90,146,109⟩ [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146] (segment 7 244) [] = 127969652378509090393331318942741224060 :=
  glue _ _ _ unit4_0 unit4_1 unit4_2

theorem room6626 : Room true ⟨6,6,2,6⟩ := by
  apply trial_sound (w := ⟨90,90,146,109⟩) (U := [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146]) (n := 244)
    (C := [(1,463),(2,426),(3,481),(4,187),(5,323),(10,146)])
  rw [trial,sum4]
  decide +kernel

end NDCSGeneral.Q3.Grid
