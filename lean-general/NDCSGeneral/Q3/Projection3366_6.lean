import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj33664312 : testRow ⟨3,3,6,6⟩ ⟨4,3,1,2⟩ (final3366 ⟨4,3,1,2⟩) = true := by decide +kernel
theorem proj33664321 : testRow ⟨3,3,6,6⟩ ⟨4,3,2,1⟩ (final3366 ⟨4,3,2,1⟩) = true := by decide +kernel
theorem proj33664411 : testRow ⟨3,3,6,6⟩ ⟨4,4,1,1⟩ (final3366 ⟨4,4,1,1⟩) = true := by decide +kernel
theorem proj33665311 : testRow ⟨3,3,6,6⟩ ⟨5,3,1,1⟩ (final3366 ⟨5,3,1,1⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
