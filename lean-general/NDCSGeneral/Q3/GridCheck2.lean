import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem mix5356 : Cheap true ⟨5,3,5,6⟩ :=
  test_sound (show test true ⟨5,3,5,6⟩ ⟨100,100,120,106⟩ [5974, 3938, 2654, 1802, 1200, 600, 480, 360, 240, 120] [(1, 752), (2, 432), (3, 250), (4, 2), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix5365 : Cheap true ⟨5,3,6,5⟩ :=
  test_sound (show test true ⟨5,3,6,5⟩ ⟨100,100,106,120⟩ [5974, 3938, 2654, 1802, 1200, 600, 480, 360, 240, 120] [(1, 752), (2, 432), (3, 250), (4, 2), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix5446 : Cheap true ⟨5,4,4,6⟩ :=
  test_sound (show test true ⟨5,4,4,6⟩ ⟨80,100,118,90⟩ [5476, 3664, 2376, 1550, 1062, 590, 472, 354, 236, 118] [(1, 524), (2, 462), (3, 338), (4, 16), (5, 354), (10, 118)] 0 = true by decide +kernel)

theorem mix5455 : Cheap true ⟨5,4,5,5⟩ :=
  test_sound (show test true ⟨5,4,5,5⟩ ⟨100,100,120,120⟩ [6180, 4080, 2740, 1800, 1200, 600, 480, 360, 240, 120] [(1, 760), (2, 400), (3, 340), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix5464 : Cheap true ⟨5,4,6,4⟩ :=
  test_sound (show test true ⟨5,4,6,4⟩ ⟨80,100,90,118⟩ [5476, 3664, 2376, 1550, 1062, 590, 472, 354, 236, 118] [(1, 524), (2, 462), (3, 338), (4, 16), (5, 354), (10, 118)] 0 = true by decide +kernel)

theorem mix5536 : Cheap true ⟨5,5,3,6⟩ :=
  test_sound (show test true ⟨5,5,3,6⟩ ⟨93,93,112,99⟩ [5901, 4041, 2642, 1683, 1116, 560, 448, 336, 224, 112] [(1, 461), (2, 440), (3, 392), (4, 11), (5, 444), (10, 112)] 0 = true by decide +kernel)

theorem mix5545 : Cheap true ⟨5,5,4,5⟩ :=
  test_sound (show test true ⟨5,5,4,5⟩ ⟨100,100,134,120⟩ [6458, 4322, 2868, 1800, 1206, 670, 536, 402, 268, 134] [(1, 682), (2, 386), (3, 474), (4, 58), (5, 402), (10, 134)] 0 = true by decide +kernel)

theorem mix5546 : Cheap true ⟨5,5,4,6⟩ :=
  test_sound (show test true ⟨5,5,4,6⟩ ⟨100,100,133,106⟩ [6545, 4377, 2866, 1802, 1200, 665, 532, 399, 266, 133] [(1, 657), (2, 447), (3, 462), (4, 67), (5, 402), (10, 133)] 0 = true by decide +kernel)

theorem mix5554 : Cheap true ⟨5,5,5,4⟩ :=
  test_sound (show test true ⟨5,5,5,4⟩ ⟨100,100,120,134⟩ [6458, 4322, 2868, 1800, 1206, 670, 536, 402, 268, 134] [(1, 682), (2, 386), (3, 474), (4, 58), (5, 402), (10, 134)] 0 = true by decide +kernel)

theorem mix5555 : Cheap true ⟨5,5,5,5⟩ :=
  test_sound (show test true ⟨5,5,5,5⟩ ⟨100,100,120,120⟩ [6480, 4280, 2840, 1800, 1200, 600, 480, 360, 240, 120] [(1, 760), (2, 400), (3, 440), (5, 480), (10, 120)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
