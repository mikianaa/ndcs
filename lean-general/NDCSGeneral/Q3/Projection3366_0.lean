import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj33661135 : testRow ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ (final3366 ⟨1,1,3,5⟩) = true := by decide +kernel
theorem proj33661144 : testRow ⟨3,3,6,6⟩ ⟨1,1,4,4⟩ (final3366 ⟨1,1,4,4⟩) = true := by decide +kernel
theorem proj33661153 : testRow ⟨3,3,6,6⟩ ⟨1,1,5,3⟩ (final3366 ⟨1,1,5,3⟩) = true := by decide +kernel
theorem proj33661234 : testRow ⟨3,3,6,6⟩ ⟨1,2,3,4⟩ (final3366 ⟨1,2,3,4⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
