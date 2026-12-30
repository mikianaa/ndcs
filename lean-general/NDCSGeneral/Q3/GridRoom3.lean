import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem room6446 : Room true ⟨6,4,4,6⟩ :=
  trial_sound (show trial true ⟨6,4,4,6⟩ ⟨67,100,115,88⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

theorem room6455 : Room true ⟨6,4,5,5⟩ :=
  trial_sound (show trial true ⟨6,4,5,5⟩ ⟨82,100,116,116⟩ [6006, 3954, 2654, 1740, 1160, 582, 464, 348, 232, 116] [(1, 752), (2, 386), (3, 334), (4, 2), (5, 460), (6, 2), (10, 116)] 0 = true by decide +kernel)

theorem room6464 : Room true ⟨6,4,6,4⟩ :=
  trial_sound (show trial true ⟨6,4,6,4⟩ ⟨67,100,88,115⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

theorem room6536 : Room true ⟨6,5,3,6⟩ :=
  trial_sound (show trial true ⟨6,5,3,6⟩ ⟨83,100,117,103⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem room6545 : Room true ⟨6,5,4,5⟩ :=
  trial_sound (show trial true ⟨6,5,4,5⟩ ⟨83,100,130,117⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem room6554 : Room true ⟨6,5,5,4⟩ :=
  trial_sound (show trial true ⟨6,5,5,4⟩ ⟨83,100,117,130⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem room6563 : Room true ⟨6,5,6,3⟩ :=
  trial_sound (show trial true ⟨6,5,6,3⟩ ⟨83,100,103,117⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem room6635 : Room true ⟨6,6,3,5⟩ :=
  trial_sound (show trial true ⟨6,6,3,5⟩ ⟨100,100,133,133⟩ [7126, 4862, 3266, 2000, 1330, 665, 532, 399, 266, 133] [(1, 668), (2, 330), (3, 596), (4, 5), (5, 532), (10, 133)] 0 = true by decide +kernel)

theorem room6644 : Room true ⟨6,6,4,4⟩ :=
  trial_sound (show trial true ⟨6,6,4,4⟩ ⟨100,100,154,154⟩ [7280, 4848, 3308, 2002, 1386, 770, 616, 462, 308, 154] [(1, 892), (2, 234), (3, 690), (5, 462), (10, 154)] 0 = true by decide +kernel)

theorem room6653 : Room true ⟨6,6,5,3⟩ :=
  trial_sound (show trial true ⟨6,6,5,3⟩ ⟨100,100,133,133⟩ [7126, 4862, 3266, 2000, 1330, 665, 532, 399, 266, 133] [(1, 668), (2, 330), (3, 596), (4, 5), (5, 532), (10, 133)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
