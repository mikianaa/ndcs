import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9611

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9611 : good (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9611 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨9310000,9785000,9029083,10094000⟩ (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 2096347729541182296208343171250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨9310000,9785000,9029083,10094000⟩ (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9611_0) (ticket_bound (by decide) verify9611_1) (ticket_bound (by decide) verify9611_2) (ticket_bound (by decide) verify9611_3) (ticket_bound (by decide) verify9611_4) (ticket_bound (by decide) verify9611_5) (ticket_bound (by decide) verify9611_6) (ticket_bound (by decide) verify9611_7) (ticket_bound (by decide) verify9611_8) (ticket_bound (by decide) verify9611_9) (ticket_bound (by decide) verify9611_10) (ticket_bound (by decide) verify9611_11) (ticket_bound (by decide) verify9611_12) (ticket_bound (by decide) verify9611_13) (ticket_bound (by decide) verify9611_14) (ticket_bound (by decide) verify9611_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9611_0_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 29407959233640000 := by apply early_test; decide +kernel

theorem front9611_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 20901602360145000 := by apply early_test; decide +kernel

theorem front9611_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 5367046127495000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 5367046127495000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 16274645472625000 := by apply early_test; decide +kernel

theorem front9611_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 4224180206115000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 4224180206115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 3197800347515000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 3197800347515000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 579043045285000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 579043045285000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 13777404493642500 := by apply early_test; decide +kernel

theorem front9611_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 3398677402157500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 3398677402157500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 2572064152697500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 2572064152697500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 450964494622500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 450964494622500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 2383958249902500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 2383958249902500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 416903139017500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 416903139017500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 314793319157500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 314793319157500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9611_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 42228227362500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 42228227362500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early9611 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨9310000,9785000,9029083,10094000⟩ (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ none none none ≤ 103309270271380000 := by
  have t := stage_sum front9611_0_0_1153 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9611_1_0_any (front9611_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9611_2_0_any (front9611_2_1_any none) (front9611_2_2_any none) (front9611_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨9310000,9785000,9029083,10094000⟩ (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9611_3_0_any (front9611_3_1_any none) (front9611_3_2_any none) (front9611_3_3_any none) (front9611_3_4_any none) (front9611_3_5_any none) (front9611_3_6_any none) (front9611_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9611 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨9310000,9785000,9029083,10094000⟩ (four ⟨27,32,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 2096347729541182296208343171250 ⟨1,1,5,3⟩ none none none :=
  strict_of early9611 (by decide +kernel)
theorem dead9611 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ none none none :=
  certified good9611 later9611 strict9611

end NDCSGeneral.Q3.Eleven
