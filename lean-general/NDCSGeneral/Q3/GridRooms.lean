import NDCSGeneral.Q3.GridRoom0
import NDCSGeneral.Q3.GridRoom1
import NDCSGeneral.Q3.GridRoom2
import NDCSGeneral.Q3.GridRoom3
import NDCSGeneral.Q3.GridRoom4
import NDCSGeneral.Q3.GridRoom5
import NDCSGeneral.Q3.GridMixed

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
theorem room_prices {x y : Vec} (hx : x ∈ options true) (hy : y ∈ options true) :
    Room true (remain x y) := by
  have m := mixed_reach x hx y hy
  generalize remain x y = r at *
  simp only [mixedList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact room2466
  · exact room3366
  · exact room3456
  · exact room3465
  · exact room3556
  · exact room3565
  · exact room4266
  · exact room4356
  · exact room4365
  · exact room4446
  · exact room4455
  · exact room4456
  · exact room4464
  · exact room4465
  · exact room4546
  · exact room4555
  · exact room4564
  · exact room4646
  · exact room4655
  · exact room4664
  · exact room5356
  · exact room5365
  · exact room5446
  · exact room5455
  · exact room5464
  · exact room5536
  · exact room5545
  · exact room5546
  · exact room5554
  · exact room5555
  · exact room5563
  · exact room5564
  · exact room5636
  · exact room5645
  · exact room5654
  · exact room5663
  · exact room6446
  · exact room6455
  · exact room6464
  · exact room6536
  · exact room6545
  · exact room6554
  · exact room6563
  · exact room6626
  · exact room6635
  · exact room6644
  · exact room6653
  · exact room6662

end NDCSGeneral.Q3.Grid
