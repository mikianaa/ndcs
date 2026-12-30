import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem mix4455 : Cheap true ⟨4,4,5,5⟩ :=
  test_sound (show test true ⟨4,4,5,5⟩ ⟨100,100,107,107⟩ [5568, 3698, 2414, 1605, 1100, 600, 428, 321, 214, 107] [(1, 586), (2, 475), (3, 304), (4, 5), (5, 328), (6, 65), (10, 107)] 0 = true by decide +kernel)

theorem mix4456 : Cheap true ⟨4,4,5,6⟩ :=
  test_sound (show test true ⟨4,4,5,6⟩ ⟨100,100,109,95⟩ [5677, 3762, 2423, 1635, 1100, 600, 436, 327, 218, 109] [(1, 576), (2, 551), (3, 253), (4, 35), (5, 336), (6, 55), (10, 109)] 0 = true by decide +kernel)

theorem mix4464 : Cheap true ⟨4,4,6,4⟩ :=
  test_sound (show test true ⟨4,4,6,4⟩ ⟨100,100,93,123⟩ [5628, 3778, 2446, 1609, 1107, 615, 492, 369, 246, 123] [(1, 518), (2, 495), (3, 335), (4, 10), (5, 369), (10, 123)] 0 = true by decide +kernel)

theorem mix4465 : Cheap true ⟨4,4,6,5⟩ :=
  test_sound (show test true ⟨4,4,6,5⟩ ⟨100,100,95,109⟩ [5677, 3762, 2423, 1635, 1100, 600, 436, 327, 218, 109] [(1, 576), (2, 551), (3, 253), (4, 35), (5, 336), (6, 55), (10, 109)] 0 = true by decide +kernel)

theorem mix4546 : Cheap true ⟨4,5,4,6⟩ :=
  test_sound (show test true ⟨4,5,4,6⟩ ⟨100,80,118,90⟩ [5476, 3664, 2376, 1550, 1062, 590, 472, 354, 236, 118] [(1, 524), (2, 462), (3, 338), (4, 16), (5, 354), (10, 118)] 0 = true by decide +kernel)

theorem mix4555 : Cheap true ⟨4,5,5,5⟩ :=
  test_sound (show test true ⟨4,5,5,5⟩ ⟨100,100,120,120⟩ [6180, 4080, 2740, 1800, 1200, 600, 480, 360, 240, 120] [(1, 760), (2, 400), (3, 340), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix4564 : Cheap true ⟨4,5,6,4⟩ :=
  test_sound (show test true ⟨4,5,6,4⟩ ⟨100,80,90,118⟩ [5476, 3664, 2376, 1550, 1062, 590, 472, 354, 236, 118] [(1, 524), (2, 462), (3, 338), (4, 16), (5, 354), (10, 118)] 0 = true by decide +kernel)

theorem mix4646 : Cheap true ⟨4,6,4,6⟩ :=
  test_sound (show test true ⟨4,6,4,6⟩ ⟨100,67,115,88⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

theorem mix4655 : Cheap true ⟨4,6,5,5⟩ :=
  test_sound (show test true ⟨4,6,5,5⟩ ⟨100,82,116,116⟩ [6006, 3954, 2654, 1740, 1160, 582, 464, 348, 232, 116] [(1, 752), (2, 386), (3, 334), (4, 2), (5, 460), (6, 2), (10, 116)] 0 = true by decide +kernel)

theorem mix4664 : Cheap true ⟨4,6,6,4⟩ :=
  test_sound (show test true ⟨4,6,6,4⟩ ⟨100,67,88,115⟩ [5384, 3594, 2337, 1511, 1035, 575, 460, 345, 230, 115] [(1, 533), (2, 431), (3, 350), (4, 16), (5, 345), (10, 115)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
