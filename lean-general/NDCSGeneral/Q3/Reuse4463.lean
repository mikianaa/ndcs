import NDCSGeneral.Q3.Apply4463

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem front4463_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 1065169753440000 := by apply early_test; decide +kernel

theorem front4463_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 676365102075000 := by apply early_test; decide +kernel

theorem front4463_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 677378086515000 := by apply early_test; decide +kernel

theorem front4463_1_0_3511 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 676417426035000 := by apply early_test; decide +kernel

theorem early3612 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none ≤ 3464888142900000 := by
  have t := stage_sum front4463_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front4463_1_0_1153 (front4463_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4463_2_0_any (front4463_2_1_any none) (front4463_2_2_any none) (front4463_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4463_3_0_any (front4463_3_1_any none) (front4463_3_2_any none) (front4463_3_3_any none) (front4463_3_4_any none) (front4463_3_5_any none) (front4463_3_6_any none) (front4463_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3612 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 68637815194552468924757456875 ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early3612 (by decide +kernel)
theorem dead3612 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good4463 later4463 strict3612

theorem early3734 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none ≤ 3465901127340000 := by
  have t := stage_sum front4463_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front4463_1_0_1144 (front4463_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4463_2_0_any (front4463_2_1_any none) (front4463_2_2_any none) (front4463_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4463_3_0_any (front4463_3_1_any none) (front4463_3_2_any none) (front4463_3_3_any none) (front4463_3_4_any none) (front4463_3_5_any none) (front4463_3_6_any none) (front4463_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3734 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 68637815194552468924757456875 ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early3734 (by decide +kernel)
theorem dead3734 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good4463 later4463 strict3734

theorem early6164 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none ≤ 3464940466860000 := by
  have t := stage_sum front4463_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front4463_1_0_3511 (front4463_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4463_2_0_any (front4463_2_1_any none) (front4463_2_2_any none) (front4463_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨321970,321970,262449,300000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4463_3_0_any (front4463_3_1_any none) (front4463_3_2_any none) (front4463_3_3_any none) (front4463_3_4_any none) (front4463_3_5_any none) (front4463_3_6_any none) (front4463_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6164 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨321970,321970,262449,300000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 68637815194552468924757456875 ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early6164 (by decide +kernel)
theorem dead6164 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good4463 later4463 strict6164

end NDCSGeneral.Q3.Eleven
