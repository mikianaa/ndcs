import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5814

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5814 : good (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5814 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 205387976817434270976532221250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5814_0) (ticket_bound (by decide) verify5814_1) (ticket_bound (by decide) verify5814_2) (ticket_bound (by decide) verify5814_3) (ticket_bound (by decide) verify5814_4) (ticket_bound (by decide) verify5814_5) (ticket_bound (by decide) verify5814_6) (ticket_bound (by decide) verify5814_7) (ticket_bound (by decide) verify5814_8) (ticket_bound (by decide) verify5814_9) (ticket_bound (by decide) verify5814_10) (ticket_bound (by decide) verify5814_11) (ticket_bound (by decide) verify5814_12) (ticket_bound (by decide) verify5814_13) (ticket_bound (by decide) verify5814_14) (ticket_bound (by decide) verify5814_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5814_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 3045959002320000 := by apply early_test; decide +kernel

theorem front5814_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 2031507969855000 := by apply early_test; decide +kernel

theorem front5814_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 486720389805000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 486720389805000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1609691548805000 := by apply early_test; decide +kernel

theorem front5814_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 389259114405000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 389259114405000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 320540634565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 320540634565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 52668560795000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 52668560795000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1370784587817500 := by apply early_test; decide +kernel

theorem front5814_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 308828432362500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 308828432362500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 258042691562500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 258042691562500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 41029998027500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 41029998027500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 239187360117500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 239187360117500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 37931847392500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 37931847392500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 31778714222500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 31778714222500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3852190407500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3852190407500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5814_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 3039716194320000 := by apply early_test; decide +kernel

theorem front5814_0_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,3,2⟩) [] [] ≤ 2982546950760000 := by apply early_test; decide +kernel

theorem front5814_0_0_3331 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,3,1⟩) [] [] ≤ 2976304142760000 := by apply early_test; decide +kernel

theorem early5814 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 10227783042460000 := by
  have t := stage_sum front5814_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5814_1_0_any (front5814_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5814_2_0_any (front5814_2_1_any none) (front5814_2_2_any none) (front5814_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5814_3_0_any (front5814_3_1_any none) (front5814_3_2_any none) (front5814_3_3_any none) (front5814_3_4_any none) (front5814_3_5_any none) (front5814_3_6_any none) (front5814_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5814 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205387976817434270976532221250 ⟨2,4,2,2⟩ none none none :=
  strict_of early5814 (by decide +kernel)
theorem dead5814 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2,4,2,2⟩ none none none :=
  certified good5814 later5814 strict5814

theorem early6061 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 10221540234460000 := by
  have t := stage_sum front5814_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5814_1_0_any (front5814_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5814_2_0_any (front5814_2_1_any none) (front5814_2_2_any none) (front5814_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5814_3_0_any (front5814_3_1_any none) (front5814_3_2_any none) (front5814_3_3_any none) (front5814_3_4_any none) (front5814_3_5_any none) (front5814_3_6_any none) (front5814_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6061 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205387976817434270976532221250 ⟨3,4,2,1⟩ none none none :=
  strict_of early6061 (by decide +kernel)
theorem dead6061 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,4,2,1⟩ none none none :=
  certified good5814 later5814 strict6061

theorem early8323 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,3,2⟩ none none none ≤ 10164370990900000 := by
  have t := stage_sum front5814_0_0_2332 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5814_1_0_any (front5814_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5814_2_0_any (front5814_2_1_any none) (front5814_2_2_any none) (front5814_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5814_3_0_any (front5814_3_1_any none) (front5814_3_2_any none) (front5814_3_3_any none) (front5814_3_4_any none) (front5814_3_5_any none) (front5814_3_6_any none) (front5814_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8323 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205387976817434270976532221250 ⟨2,3,3,2⟩ none none none :=
  strict_of early8323 (by decide +kernel)
theorem dead8323 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2,3,3,2⟩ none none none :=
  certified good5814 later5814 strict8323

theorem early8554 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,3,1⟩ none none none ≤ 10158128182900000 := by
  have t := stage_sum front5814_0_0_3331 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5814_1_0_any (front5814_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5814_2_0_any (front5814_2_1_any none) (front5814_2_2_any none) (front5814_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨966460,967120,783189,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5814_3_0_any (front5814_3_1_any none) (front5814_3_2_any none) (front5814_3_3_any none) (front5814_3_4_any none) (front5814_3_5_any none) (front5814_3_6_any none) (front5814_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8554 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨966460,967120,783189,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205387976817434270976532221250 ⟨3,3,3,1⟩ none none none :=
  strict_of early8554 (by decide +kernel)
theorem dead8554 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,3,3,1⟩ none none none :=
  certified good5814 later5814 strict8554

end NDCSGeneral.Q3.Eleven
