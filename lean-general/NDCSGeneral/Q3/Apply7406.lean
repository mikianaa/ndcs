import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7406

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7406 : good (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7406 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨4010600,4125759,2885976,3720000⟩ (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 830811005446352339212468457500 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨4010600,4125759,2885976,3720000⟩ (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7406_0) (ticket_bound (by decide) verify7406_1) (ticket_bound (by decide) verify7406_2) (ticket_bound (by decide) verify7406_3) (ticket_bound (by decide) verify7406_4) (ticket_bound (by decide) verify7406_5) (ticket_bound (by decide) verify7406_6) (ticket_bound (by decide) verify7406_7) (ticket_bound (by decide) verify7406_8) (ticket_bound (by decide) verify7406_9) (ticket_bound (by decide) verify7406_10) (ticket_bound (by decide) verify7406_11) (ticket_bound (by decide) verify7406_12) (ticket_bound (by decide) verify7406_13) (ticket_bound (by decide) verify7406_14) (ticket_bound (by decide) verify7406_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7406_0_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,5,1,1⟩) [] [] ≤ 12918163723920000 := by apply early_test; decide +kernel

theorem front7406_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 8289977654205000 := by apply early_test; decide +kernel

theorem front7406_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1907806922710000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1907806922710000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 6554523762780000 := by apply early_test; decide +kernel

theorem front7406_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1499670111640000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1499670111640000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1308224120680000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1308224120680000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 206529918240000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 206529918240000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 5562375589585000 := by apply early_test; decide +kernel

theorem front7406_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1207369469595000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1207369469595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 1052664716115000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 1052664716115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 160927621275000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 160927621275000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 975710356075000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 975710356075000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 148778802555000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 148778802555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 129212395635000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 129212395635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7406_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 15141796635000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 15141796635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early7406 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨4010600,4125759,2885976,3720000⟩ (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ none none none ≤ 41937076961645000 := by
  have t := stage_sum front7406_0_0_3511 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7406_1_0_any (front7406_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7406_2_0_any (front7406_2_1_any none) (front7406_2_2_any none) (front7406_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨4010600,4125759,2885976,3720000⟩ (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7406_3_0_any (front7406_3_1_any none) (front7406_3_2_any none) (front7406_3_3_any none) (front7406_3_4_any none) (front7406_3_5_any none) (front7406_3_6_any none) (front7406_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7406 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨4010600,4125759,2885976,3720000⟩ (four ⟨37,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 830811005446352339212468457500 ⟨3,5,1,1⟩ none none none :=
  strict_of early7406 (by decide +kernel)
theorem dead7406 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,5,1,1⟩ none none none :=
  certified good7406 later7406 strict7406

end NDCSGeneral.Q3.Eleven
