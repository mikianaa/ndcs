import NDCSGeneral.Q3.Apply7974

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem front7974_0_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,4,4⟩) [] [] ≤ 539384392560000 := by apply early_test; decide +kernel

theorem front7974_1_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩) [] [13] ≤ 213896781540000 := by apply early_test; decide +kernel

theorem early15429 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none ≤ 1519127687690000 := by
  have t := stage_sum front7974_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩)) front7974_1_0_3232 (front7974_1_1_any (some ⟨3,2,3,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7974_2_0_any (front7974_2_1_any none) (front7974_2_2_any none) (front7974_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7974_3_0_any (front7974_3_1_any none) (front7974_3_2_any none) (front7974_3_3_any none) (front7974_3_4_any none) (front7974_3_5_any none) (front7974_3_6_any none) (front7974_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict15429 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30127565451531496486094947500 ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none :=
  strict_of early15429 (by decide +kernel)
theorem dead15429 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none :=
  certified good7974 later7974 strict15429

end NDCSGeneral.Q3.Eleven
