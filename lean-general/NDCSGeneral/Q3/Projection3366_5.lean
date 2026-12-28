import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj33663412 : testRow ⟨3,3,6,6⟩ ⟨3,4,1,2⟩ (final3366 ⟨3,4,1,2⟩) = true := by decide +kernel
theorem proj33663421 : testRow ⟨3,3,6,6⟩ ⟨3,4,2,1⟩ (final3366 ⟨3,4,2,1⟩) = true := by decide +kernel
theorem proj33663511 : testRow ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ (final3366 ⟨3,5,1,1⟩) = true := by decide +kernel
theorem proj33664222 : testRow ⟨3,3,6,6⟩ ⟨4,2,2,2⟩ (final3366 ⟨4,2,2,2⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
