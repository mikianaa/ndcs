import NDCSGeneral.Q3.GridCheck0
import NDCSGeneral.Q3.GridCheck1
import NDCSGeneral.Q3.GridCheck2
import NDCSGeneral.Q3.GridCheck3
import NDCSGeneral.Q3.GridCheck4
import NDCSGeneral.Q3.GridCheck5

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def mixedList : List Vec := [⟨2,4,6,6⟩,
  ⟨3,3,6,6⟩,
  ⟨3,4,5,6⟩,
  ⟨3,4,6,5⟩,
  ⟨3,5,5,6⟩,
  ⟨3,5,6,5⟩,
  ⟨4,2,6,6⟩,
  ⟨4,3,5,6⟩,
  ⟨4,3,6,5⟩,
  ⟨4,4,4,6⟩,
  ⟨4,4,5,5⟩,
  ⟨4,4,5,6⟩,
  ⟨4,4,6,4⟩,
  ⟨4,4,6,5⟩,
  ⟨4,5,4,6⟩,
  ⟨4,5,5,5⟩,
  ⟨4,5,6,4⟩,
  ⟨4,6,4,6⟩,
  ⟨4,6,5,5⟩,
  ⟨4,6,6,4⟩,
  ⟨5,3,5,6⟩,
  ⟨5,3,6,5⟩,
  ⟨5,4,4,6⟩,
  ⟨5,4,5,5⟩,
  ⟨5,4,6,4⟩,
  ⟨5,5,3,6⟩,
  ⟨5,5,4,5⟩,
  ⟨5,5,4,6⟩,
  ⟨5,5,5,4⟩,
  ⟨5,5,5,5⟩,
  ⟨5,5,6,3⟩,
  ⟨5,5,6,4⟩,
  ⟨5,6,3,6⟩,
  ⟨5,6,4,5⟩,
  ⟨5,6,5,4⟩,
  ⟨5,6,6,3⟩,
  ⟨6,4,4,6⟩,
  ⟨6,4,5,5⟩,
  ⟨6,4,6,4⟩,
  ⟨6,5,3,6⟩,
  ⟨6,5,4,5⟩,
  ⟨6,5,5,4⟩,
  ⟨6,5,6,3⟩,
  ⟨6,6,2,6⟩,
  ⟨6,6,3,5⟩,
  ⟨6,6,4,4⟩,
  ⟨6,6,5,3⟩,
  ⟨6,6,6,2⟩]

theorem mixed_reach :
    ∀ x ∈ options true, ∀ y ∈ options true, remain x y ∈ mixedList := by decide +kernel

theorem mixed_prices {x y : Vec} (hx : x ∈ options true) (hy : y ∈ options true) :
    Cheap true (remain x y) := by
  have m := mixed_reach x hx y hy
  generalize remain x y = r at *
  simp only [mixedList,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mix2466
  · exact mix3366
  · exact mix3456
  · exact mix3465
  · exact mix3556
  · exact mix3565
  · exact mix4266
  · exact mix4356
  · exact mix4365
  · exact mix4446
  · exact mix4455
  · exact mix4456
  · exact mix4464
  · exact mix4465
  · exact mix4546
  · exact mix4555
  · exact mix4564
  · exact mix4646
  · exact mix4655
  · exact mix4664
  · exact mix5356
  · exact mix5365
  · exact mix5446
  · exact mix5455
  · exact mix5464
  · exact mix5536
  · exact mix5545
  · exact mix5546
  · exact mix5554
  · exact mix5555
  · exact mix5563
  · exact mix5564
  · exact mix5636
  · exact mix5645
  · exact mix5654
  · exact mix5663
  · exact mix6446
  · exact mix6455
  · exact mix6464
  · exact mix6536
  · exact mix6545
  · exact mix6554
  · exact mix6563
  · exact mix6626
  · exact mix6635
  · exact mix6644
  · exact mix6653
  · exact mix6662

end NDCSGeneral.Q3.Grid
