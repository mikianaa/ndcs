import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24661243 : testRow ⟨2,4,6,6⟩ ⟨1,2,4,3⟩ (final2466 ⟨1,2,4,3⟩) = true := by decide +kernel
theorem proj24661333 : testRow ⟨2,4,6,6⟩ ⟨1,3,3,3⟩ (final2466 ⟨1,3,3,3⟩) = true := by decide +kernel
theorem proj24662134 : testRow ⟨2,4,6,6⟩ ⟨2,1,3,4⟩ (final2466 ⟨2,1,3,4⟩) = true := by decide +kernel
theorem proj24662143 : testRow ⟨2,4,6,6⟩ ⟨2,1,4,3⟩ (final2466 ⟨2,1,4,3⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
