import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem mix2466 : Cheap true ⟨2,4,6,6⟩ :=
  test_sound (show test true ⟨2,4,6,6⟩ ⟨1,1,1,1⟩ [52, 34, 25, 17, 11, 6, 4, 3, 2, 1] [(1, 9), (2, 1), (3, 2), (4, 1), (5, 3), (6, 1), (10, 1)] 0 = true by decide +kernel)

theorem mix3366 : Cheap true ⟨3,3,6,6⟩ :=
  test_sound (show test true ⟨3,3,6,6⟩ ⟨1,1,1,1⟩ [52, 34, 25, 17, 11, 6, 4, 3, 2, 1] [(1, 9), (2, 1), (3, 2), (4, 1), (5, 3), (6, 1), (10, 1)] 0 = true by decide +kernel)

theorem mix3456 : Cheap true ⟨3,4,5,6⟩ :=
  test_sound (show test true ⟨3,4,5,6⟩ ⟨100,100,107,93⟩ [5323, 3530, 2381, 1609, 1100, 600, 428, 321, 214, 107] [(1, 644), (2, 377), (3, 263), (4, 9), (5, 328), (6, 65), (10, 107)] 0 = true by decide +kernel)

theorem mix3465 : Cheap true ⟨3,4,6,5⟩ :=
  test_sound (show test true ⟨3,4,6,5⟩ ⟨100,100,93,107⟩ [5323, 3530, 2381, 1609, 1100, 600, 428, 321, 214, 107] [(1, 644), (2, 377), (3, 263), (4, 9), (5, 328), (6, 65), (10, 107)] 0 = true by decide +kernel)

theorem mix3556 : Cheap true ⟨3,5,5,6⟩ :=
  test_sound (show test true ⟨3,5,5,6⟩ ⟨100,100,120,106⟩ [5974, 3938, 2654, 1802, 1200, 600, 480, 360, 240, 120] [(1, 752), (2, 432), (3, 250), (4, 2), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix3565 : Cheap true ⟨3,5,6,5⟩ :=
  test_sound (show test true ⟨3,5,6,5⟩ ⟨100,100,106,120⟩ [5974, 3938, 2654, 1802, 1200, 600, 480, 360, 240, 120] [(1, 752), (2, 432), (3, 250), (4, 2), (5, 480), (10, 120)] 0 = true by decide +kernel)

theorem mix4266 : Cheap true ⟨4,2,6,6⟩ :=
  test_sound (show test true ⟨4,2,6,6⟩ ⟨1,1,1,1⟩ [52, 34, 25, 17, 11, 6, 4, 3, 2, 1] [(1, 9), (2, 1), (3, 2), (4, 1), (5, 3), (6, 1), (10, 1)] 0 = true by decide +kernel)

theorem mix4356 : Cheap true ⟨4,3,5,6⟩ :=
  test_sound (show test true ⟨4,3,5,6⟩ ⟨100,100,107,93⟩ [5323, 3530, 2381, 1609, 1100, 600, 428, 321, 214, 107] [(1, 644), (2, 377), (3, 263), (4, 9), (5, 328), (6, 65), (10, 107)] 0 = true by decide +kernel)

theorem mix4365 : Cheap true ⟨4,3,6,5⟩ :=
  test_sound (show test true ⟨4,3,6,5⟩ ⟨100,100,93,107⟩ [5323, 3530, 2381, 1609, 1100, 600, 428, 321, 214, 107] [(1, 644), (2, 377), (3, 263), (4, 9), (5, 328), (6, 65), (10, 107)] 0 = true by decide +kernel)

theorem mix4446 : Cheap true ⟨4,4,4,6⟩ :=
  test_sound (show test true ⟨4,4,4,6⟩ ⟨100,100,123,93⟩ [5628, 3778, 2446, 1609, 1107, 615, 492, 369, 246, 123] [(1, 518), (2, 495), (3, 335), (4, 10), (5, 369), (10, 123)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
