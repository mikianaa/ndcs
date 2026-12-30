import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24663232 : testRow ⟨2,4,6,6⟩ ⟨3,2,3,2⟩ (final2466 ⟨3,2,3,2⟩) = true := by decide +kernel
theorem proj24663313 : testRow ⟨2,4,6,6⟩ ⟨3,3,1,3⟩ (final2466 ⟨3,3,1,3⟩) = true := by decide +kernel
theorem proj24663322 : testRow ⟨2,4,6,6⟩ ⟨3,3,2,2⟩ (final2466 ⟨3,3,2,2⟩) = true := by decide +kernel
theorem proj24663331 : testRow ⟨2,4,6,6⟩ ⟨3,3,3,1⟩ (final2466 ⟨3,3,3,1⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
