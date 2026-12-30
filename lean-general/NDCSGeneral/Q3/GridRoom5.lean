import NDCSGeneral.Q3.GridGlue
import NDCSGeneral.Q3.GridUnit50
import NDCSGeneral.Q3.GridUnit51
import NDCSGeneral.Q3.GridUnit52

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
theorem sum5 : gather true ⟨6,6,6,2⟩ ⟨90,90,109,146⟩ [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146] (segment 7 244) [] = 127969652378509090393331318942741224060 :=
  glue _ _ _ unit5_0 unit5_1 unit5_2

theorem room6662 : Room true ⟨6,6,6,2⟩ := by
  apply trial_sound (w := ⟨90,90,109,146⟩) (U := [6581, 4555, 2992, 1855, 1199, 730, 584, 438, 292, 146]) (n := 244)
    (C := [(1,463),(2,426),(3,481),(4,187),(5,323),(10,146)])
  rw [trial,sum5]
  decide +kernel

end NDCSGeneral.Q3.Grid
