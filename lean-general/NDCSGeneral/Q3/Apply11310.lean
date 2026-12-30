import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes11310

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good11310 : good (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later11310 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨310320,400000,229284,286605⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 70968447884407400611475522500 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨310320,400000,229284,286605⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify11310_0) (ticket_bound (by decide) verify11310_1) (ticket_bound (by decide) verify11310_2) (ticket_bound (by decide) verify11310_3) (ticket_bound (by decide) verify11310_4) (ticket_bound (by decide) verify11310_5) (ticket_bound (by decide) verify11310_6) (ticket_bound (by decide) verify11310_7) (ticket_bound (by decide) verify11310_8) (ticket_bound (by decide) verify11310_9) (ticket_bound (by decide) verify11310_10) (ticket_bound (by decide) verify11310_11) (ticket_bound (by decide) verify11310_12) (ticket_bound (by decide) verify11310_13) (ticket_bound (by decide) verify11310_14) (ticket_bound (by decide) verify11310_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front11310_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1010178650520000 := by apply early_test; decide +kernel

theorem front11310_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 669350309030000 := by apply early_test; decide +kernel

theorem front11310_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 190187393240000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 190187393240000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 524589150780000 := by apply early_test; decide +kernel

theorem front11310_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 152424196570000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 152424196570000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 110492021730000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 110492021730000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 20351592500000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 20351592500000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 450707937615000 := by apply early_test; decide +kernel

theorem front11310_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 122247543865000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 122247543865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 88739925825000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 88739925825000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 15851145845000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 15851145845000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 82240395135000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 82240395135000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 14653993345000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 14653993345000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 10990179945000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 10990179945000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11310_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1485315845000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1485315845000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early11310 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨310320,400000,229284,286605⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ none none none ≤ 3464489751790000 := by
  have t := stage_sum front11310_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front11310_1_0_any (front11310_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front11310_2_0_any (front11310_2_1_any none) (front11310_2_2_any none) (front11310_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨310320,400000,229284,286605⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front11310_3_0_any (front11310_3_1_any none) (front11310_3_2_any none) (front11310_3_3_any none) (front11310_3_4_any none) (front11310_3_5_any none) (front11310_3_6_any none) (front11310_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11310 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨310320,400000,229284,286605⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 70968447884407400611475522500 ⟨1,1,3,5⟩ none none none :=
  strict_of early11310 (by decide +kernel)
theorem dead11310 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨1,1,3,5⟩ none none none :=
  certified good11310 later11310 strict11310

end NDCSGeneral.Q3.Eleven
