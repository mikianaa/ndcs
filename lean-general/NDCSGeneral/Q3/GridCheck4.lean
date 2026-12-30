import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem mix6545 : Cheap true ⟨6,5,4,5⟩ :=
  test_sound (show test true ⟨6,5,4,5⟩ ⟨83,100,130,117⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem mix6554 : Cheap true ⟨6,5,5,4⟩ :=
  test_sound (show test true ⟨6,5,5,4⟩ ⟨83,100,117,130⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem mix6563 : Cheap true ⟨6,5,6,3⟩ :=
  test_sound (show test true ⟨6,5,6,3⟩ ⟨83,100,103,117⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem mix6626 : Cheap true ⟨6,6,2,6⟩ :=
  test_sound (show test true ⟨6,6,2,6⟩ ⟨90,90,130,107⟩ [6463, 4481, 2960, 1819, 1177, 650, 520, 390, 260, 130] [(1, 461), (2, 380), (3, 499), (4, 115), (5, 397), (10, 130)] 120 = true by decide +kernel)

theorem mix6635 : Cheap true ⟨6,6,3,5⟩ :=
  test_sound (show test true ⟨6,6,3,5⟩ ⟨100,100,133,133⟩ [7126, 4862, 3266, 2000, 1330, 665, 532, 399, 266, 133] [(1, 668), (2, 330), (3, 596), (4, 5), (5, 532), (10, 133)] 0 = true by decide +kernel)

theorem mix6644 : Cheap true ⟨6,6,4,4⟩ :=
  test_sound (show test true ⟨6,6,4,4⟩ ⟨100,100,154,154⟩ [7280, 4848, 3308, 2002, 1386, 770, 616, 462, 308, 154] [(1, 892), (2, 234), (3, 690), (5, 462), (10, 154)] 0 = true by decide +kernel)

theorem mix6653 : Cheap true ⟨6,6,5,3⟩ :=
  test_sound (show test true ⟨6,6,5,3⟩ ⟨100,100,133,133⟩ [7126, 4862, 3266, 2000, 1330, 665, 532, 399, 266, 133] [(1, 668), (2, 330), (3, 596), (4, 5), (5, 532), (10, 133)] 0 = true by decide +kernel)

theorem mix6662 : Cheap true ⟨6,6,6,2⟩ :=
  test_sound (show test true ⟨6,6,6,2⟩ ⟨90,90,107,130⟩ [6463, 4481, 2960, 1819, 1177, 650, 520, 390, 260, 130] [(1, 461), (2, 380), (3, 499), (4, 115), (5, 397), (10, 130)] 120 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
