import NDCSGeneral.Q3.Canonical

namespace NDCSGeneral.Q3.Ten
open Grid Twenty After
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
theorem proj24664312 : testRow ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ (final2466 ⟨4,3,1,2⟩) = true := by decide +kernel
theorem proj24664321 : testRow ⟨2,4,6,6⟩ ⟨4,3,2,1⟩ (final2466 ⟨4,3,2,1⟩) = true := by decide +kernel
theorem proj24664411 : testRow ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ (final2466 ⟨4,4,1,1⟩) = true := by decide +kernel
theorem proj24665311 : testRow ⟨2,4,6,6⟩ ⟨5,3,1,1⟩ (final2466 ⟨5,3,1,1⟩) = true := by decide +kernel

end NDCSGeneral.Q3.Ten
