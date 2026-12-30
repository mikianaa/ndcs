import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24663412 : testRow ⟨2,4,6,6⟩ ⟨3,4,1,2⟩ (final2466 ⟨3,4,1,2⟩) = true := by decide +kernel
theorem proj24663421 : testRow ⟨2,4,6,6⟩ ⟨3,4,2,1⟩ (final2466 ⟨3,4,2,1⟩) = true := by decide +kernel
theorem proj24663511 : testRow ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ (final2466 ⟨3,5,1,1⟩) = true := by decide +kernel
theorem proj24664222 : testRow ⟨2,4,6,6⟩ ⟨4,2,2,2⟩ (final2466 ⟨4,2,2,2⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
