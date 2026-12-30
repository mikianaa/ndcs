import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem pure4477 : Cheap false ⟨4,4,7,7⟩ :=
  test_sound (show test false ⟨4,4,7,7⟩ ⟨100,100,73,73⟩ [5834, 4012, 2790, 1606, 1100, 600, 400, 300, 200, 100] [(1, 600), (2, 38), (3, 678), (4, 6), (5, 300), (6, 100), (10, 100)] 40 = true by decide +kernel)

theorem pure4567 : Cheap false ⟨4,5,6,7⟩ :=
  test_sound (show test false ⟨4,5,6,7⟩ ⟨100,100,92,79⟩ [6292, 4287, 2982, 1803, 1200, 600, 400, 300, 200, 100] [(1, 700), (2, 126), (3, 576), (4, 3), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure4666 : Cheap false ⟨4,6,6,6⟩ :=
  test_sound (show test false ⟨4,6,6,6⟩ ⟨100,100,100,100⟩ [6800, 4600, 3200, 2000, 1300, 600, 400, 300, 200, 100] [(1, 800), (2, 200), (3, 500), (5, 500), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure5557 : Cheap false ⟨5,5,5,7⟩ :=
  test_sound (show test false ⟨5,5,5,7⟩ ⟨100,100,105,75⟩ [6190, 4140, 2890, 1800, 1200, 600, 420, 315, 210, 105] [(1, 800), (2, 160), (3, 490), (5, 420), (6, 75), (10, 105)] 0 = true by decide +kernel)

theorem pure5566 : Cheap false ⟨5,5,6,6⟩ :=
  test_sound (show test false ⟨5,5,6,6⟩ ⟨100,100,90,90⟩ [6300, 4220, 2940, 1800, 1200, 600, 400, 300, 200, 100] [(1, 800), (2, 140), (3, 540), (5, 400), (6, 100), (10, 100)] 0 = true by decide +kernel)

theorem pure5656 : Cheap false ⟨5,6,5,6⟩ :=
  test_sound (show test false ⟨5,6,5,6⟩ ⟨100,84,100,84⟩ [5960, 3952, 2764, 1760, 1168, 584, 400, 300, 200, 100] [(1, 820), (2, 184), (3, 412), (4, 8), (5, 400), (6, 84), (10, 100)] 0 = true by decide +kernel)

end NDCSGeneral.Q3.Grid
