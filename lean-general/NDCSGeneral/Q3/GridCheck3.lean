import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem mix5563 : Cheap true ⟨5,5,6,3⟩ :=
  test_sound (show test true ⟨5,5,6,3⟩ ⟨93,93,99,112⟩ [5901, 4041, 2642, 1683, 1116, 560, 448, 336, 224, 112] [(1, 461), (2, 440), (3, 392), (4, 11), (5, 444), (10, 112)] 0 = true by decide +kernel)

theorem mix5564 : Cheap true ⟨5,5,6,4⟩ :=
  test_sound (show test true ⟨5,5,6,4⟩ ⟨100,100,106,133⟩ [6545, 4377, 2866, 1802, 1200, 665, 532, 399, 266, 133] [(1, 657), (2, 447), (3, 462), (4, 67), (5, 402), (10, 133)] 0 = true by decide +kernel)

theorem mix5636 : Cheap true ⟨5,6,3,6⟩ :=
  test_sound (show test true ⟨5,6,3,6⟩ ⟨100,83,117,103⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem mix5645 : Cheap true ⟨5,6,4,5⟩ :=
  test_sound (show test true ⟨5,6,4,5⟩ ⟨100,83,130,117⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem mix5654 : Cheap true ⟨5,6,5,4⟩ :=
  test_sound (show test true ⟨5,6,5,4⟩ ⟨100,83,117,130⟩ [6325, 4222, 2807, 1755, 1170, 650, 520, 390, 260, 130] [(1, 688), (2, 363), (3, 467), (4, 65), (5, 390), (10, 130)] 0 = true by decide +kernel)

theorem mix5663 : Cheap true ⟨5,6,6,3⟩ :=
  test_sound (show test true ⟨5,6,6,3⟩ ⟨100,83,103,117⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

theorem mix6446 : Cheap true ⟨6,4,4,6⟩ :=
  test_sound (show test true ⟨6,4,4,6⟩ ⟨67,100,115,88⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

theorem mix6455 : Cheap true ⟨6,4,5,5⟩ :=
  test_sound (show test true ⟨6,4,5,5⟩ ⟨82,100,116,116⟩ [6006, 3954, 2654, 1740, 1160, 582, 464, 348, 232, 116] [(1, 752), (2, 386), (3, 334), (4, 2), (5, 460), (6, 2), (10, 116)] 0 = true by decide +kernel)

theorem mix6464 : Cheap true ⟨6,4,6,4⟩ :=
  test_sound (show test true ⟨6,4,6,4⟩ ⟨67,100,88,115⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

theorem mix6536 : Cheap true ⟨6,5,3,6⟩ :=
  test_sound (show test true ⟨6,5,3,6⟩ ⟨83,100,117,103⟩ [6202, 4235, 2781, 1751, 1166, 585, 468, 351, 234, 117] [(1, 513), (2, 424), (3, 445), (4, 4), (5, 464), (10, 117)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
