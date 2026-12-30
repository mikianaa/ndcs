import NDCSGeneral.Q3.PureSkip

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem late2466 : LateCheap ⟨2,4,6,6⟩ :=
  lateTest_sound (show lateTest ⟨2,4,6,6⟩ ⟨100,100,80,80⟩ [5400, 3840, 2680, 1600, 1100, 600, 400, 300, 200, 100] [(1, 400), (2, 80), (3, 580), (5, 300), (6, 100), (10, 100)] 168 = true by decide +kernel)

theorem late3366 : LateCheap ⟨3,3,6,6⟩ :=
  lateTest_sound (show lateTest ⟨3,3,6,6⟩ ⟨100,100,76,76⟩ [5200, 3688, 2576, 1520, 1000, 600, 400, 300, 200, 100] [(1, 400), (2, 56), (3, 536), (4, 120), (5, 200), (6, 100), (10, 100)] 36 = true by decide +kernel)

theorem late3456 : LateCheap ⟨3,4,5,6⟩ :=
  lateTest_sound (show lateTest ⟨3,4,5,6⟩ ⟨100,100,91,76⟩ [5312, 3701, 2590, 1600, 1100, 600, 400, 300, 200, 100] [(1, 500), (2, 121), (3, 490), (5, 300), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late3466 : LateCheap ⟨3,4,6,6⟩ :=
  lateTest_sound (show lateTest ⟨3,4,6,6⟩ ⟨100,100,80,80⟩ [5500, 3840, 2680, 1600, 1100, 600, 400, 300, 200, 100] [(1, 500), (2, 80), (3, 580), (5, 300), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late3555 : LateCheap ⟨3,5,5,5⟩ :=
  lateTest_sound (show lateTest ⟨3,5,5,5⟩ ⟨100,100,100,100⟩ [5800, 4000, 2800, 1800, 1200, 600, 400, 300, 200, 100] [(1, 600), (2, 200), (3, 400), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late3566 : LateCheap ⟨3,5,6,6⟩ :=
  lateTest_sound (show lateTest ⟨3,5,6,6⟩ ⟨100,100,90,90⟩ [6100, 4220, 2940, 1800, 1200, 600, 400, 300, 200, 100] [(1, 600), (2, 140), (3, 540), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late4446 : LateCheap ⟨4,4,4,6⟩ :=
  lateTest_sound (show lateTest ⟨4,4,4,6⟩ ⟨100,100,101,73⟩ [5178, 3536, 2494, 1600, 1100, 600, 404, 303, 202, 101] [(1, 600), (2, 148), (3, 394), (5, 304), (6, 95), (10, 101)] 0 = true by decide +kernel)

theorem late4455 : LateCheap ⟨4,4,5,5⟩ :=
  lateTest_sound (show lateTest ⟨4,4,5,5⟩ ⟨100,100,89,89⟩ [5338, 3648, 2558, 1602, 1100, 600, 400, 300, 200, 100] [(1, 600), (2, 134), (3, 454), (4, 2), (5, 300), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late4456 : LateCheap ⟨4,4,5,6⟩ :=
  lateTest_sound (show lateTest ⟨4,4,5,6⟩ ⟨100,100,91,76⟩ [5412, 3701, 2590, 1600, 1100, 600, 400, 300, 200, 100] [(1, 600), (2, 121), (3, 490), (5, 300), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late4466 : LateCheap ⟨4,4,6,6⟩ :=
  lateTest_sound (show lateTest ⟨4,4,6,6⟩ ⟨100,100,80,80⟩ [5600, 3840, 2680, 1600, 1100, 600, 400, 300, 200, 100] [(1, 600), (2, 80), (3, 580), (5, 300), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late4545 : LateCheap ⟨4,5,4,5⟩ :=
  lateTest_sound (show lateTest ⟨4,5,4,5⟩ ⟨100,80,100,80⟩ [4920, 3320, 2340, 1540, 1060, 580, 400, 300, 200, 100] [(1, 620), (2, 180), (3, 320), (5, 300), (6, 80), (10, 100)] 0 = true by decide +kernel)

theorem late4555 : LateCheap ⟨4,5,5,5⟩ :=
  lateTest_sound (show lateTest ⟨4,5,5,5⟩ ⟨100,100,100,100⟩ [5900, 4000, 2800, 1800, 1200, 600, 400, 300, 200, 100] [(1, 700), (2, 200), (3, 400), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem late4556 : LateCheap ⟨4,5,5,6⟩ :=
  lateTest_sound (show lateTest ⟨4,5,5,6⟩ ⟨100,99,102,85⟩ [5963, 4048, 2829, 1787, 1192, 599, 408, 306, 204, 102] [(1, 696), (2, 177), (3, 447), (4, 2), (5, 402), (6, 89), (10, 102)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
