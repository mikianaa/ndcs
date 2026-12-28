import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24662332 : testRow ⟨2,4,6,6⟩ ⟨2,3,3,2⟩ (final2466 ⟨2,3,3,2⟩) = true := by decide +kernel
theorem proj24662422 : testRow ⟨2,4,6,6⟩ ⟨2,4,2,2⟩ (final2466 ⟨2,4,2,2⟩) = true := by decide +kernel
theorem proj24663133 : testRow ⟨2,4,6,6⟩ ⟨3,1,3,3⟩ (final2466 ⟨3,1,3,3⟩) = true := by decide +kernel
theorem proj24663223 : testRow ⟨2,4,6,6⟩ ⟨3,2,2,3⟩ (final2466 ⟨3,2,2,3⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
