import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem room5464 : Room true ⟨5,4,6,4⟩ :=
  trial_sound (show trial true ⟨5,4,6,4⟩ ⟨80,100,90,118⟩ [5476, 3664, 2376, 1550, 1062, 590, 472, 354, 236, 118] [(1, 524), (2, 462), (3, 338), (4, 16), (5, 354), (10, 118)] 0 = true by decide +kernel)

theorem room5536 : Room true ⟨5,5,3,6⟩ :=
  trial_sound (show trial true ⟨5,5,3,6⟩ ⟨93,93,112,99⟩ [5901, 4041, 2642, 1683, 1116, 560, 448, 336, 224, 112] [(1, 461), (2, 440), (3, 392), (4, 11), (5, 444), (10, 112)] 16 = true by decide +kernel)

theorem room5545 : Room true ⟨5,5,4,5⟩ :=
  trial_sound (show trial true ⟨5,5,4,5⟩ ⟨100,100,134,120⟩ [6458, 4322, 2868, 1800, 1206, 670, 536, 402, 268, 134] [(1, 682), (2, 386), (3, 474), (4, 58), (5, 402), (10, 134)] 0 = true by decide +kernel)

theorem room5546 : Room true ⟨5,5,4,6⟩ :=
  trial_sound (show trial true ⟨5,5,4,6⟩ ⟨100,100,133,106⟩ [6545, 4377, 2866, 1802, 1200, 665, 532, 399, 266, 133] [(1, 657), (2, 447), (3, 462), (4, 67), (5, 402), (10, 133)] 0 = true by decide +kernel)

theorem room5554 : Room true ⟨5,5,5,4⟩ :=
  trial_sound (show trial true ⟨5,5,5,4⟩ ⟨100,100,120,134⟩ [6458, 4322, 2868, 1800, 1206, 670, 536, 402, 268, 134] [(1, 682), (2, 386), (3, 474), (4, 58), (5, 402), (10, 134)] 0 = true by decide +kernel)

theorem room5555 : Room true ⟨5,5,5,5⟩ :=
  trial_sound (show trial true ⟨5,5,5,5⟩ ⟨100,100,120,120⟩ [6480, 4280, 2840, 1800, 1200, 600, 480, 360, 240, 120] [(1, 760), (2, 400), (3, 440), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem room5563 : Room true ⟨5,5,6,3⟩ :=
  trial_sound (show trial true ⟨5,5,6,3⟩ ⟨93,93,99,112⟩ [5901, 4041, 2642, 1683, 1116, 560, 448, 336, 224, 112] [(1, 461), (2, 440), (3, 392), (4, 11), (5, 444), (10, 112)] 16 = true by decide +kernel)

theorem room5564 : Room true ⟨5,5,6,4⟩ :=
  trial_sound (show trial true ⟨5,5,6,4⟩ ⟨100,100,106,133⟩ [6545, 4377, 2866, 1802, 1200, 665, 532, 399, 266, 133] [(1, 657), (2, 447), (3, 462), (4, 67), (5, 402), (10, 133)] 0 = true by decide +kernel)

theorem room5636 : Room true ⟨5,6,3,6⟩ :=
  trial_sound (show trial true ⟨5,6,3,6⟩ ⟨100,83,117,103⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem room5645 : Room true ⟨5,6,4,5⟩ :=
  trial_sound (show trial true ⟨5,6,4,5⟩ ⟨100,83,130,117⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem room5654 : Room true ⟨5,6,5,4⟩ :=
  trial_sound (show trial true ⟨5,6,5,4⟩ ⟨100,83,117,130⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem room5663 : Room true ⟨5,6,6,3⟩ :=
  trial_sound (show trial true ⟨5,6,6,3⟩ ⟨100,83,103,117⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
