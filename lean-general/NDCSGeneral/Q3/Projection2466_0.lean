import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24661135 : testRow ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ (final2466 ⟨1,1,3,5⟩) = true := by decide +kernel
theorem proj24661144 : testRow ⟨2,4,6,6⟩ ⟨1,1,4,4⟩ (final2466 ⟨1,1,4,4⟩) = true := by decide +kernel
theorem proj24661153 : testRow ⟨2,4,6,6⟩ ⟨1,1,5,3⟩ (final2466 ⟨1,1,5,3⟩) = true := by decide +kernel
theorem proj24661234 : testRow ⟨2,4,6,6⟩ ⟨1,2,3,4⟩ (final2466 ⟨1,2,3,4⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
