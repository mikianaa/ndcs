import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes6261

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good6261 : good (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later6261 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 17680386684221776357307762500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify6261_0) (ticket_bound (by decide) verify6261_1) (ticket_bound (by decide) verify6261_2) (ticket_bound (by decide) verify6261_3) (ticket_bound (by decide) verify6261_4) (ticket_bound (by decide) verify6261_5) (ticket_bound (by decide) verify6261_6) (ticket_bound (by decide) verify6261_7) (ticket_bound (by decide) verify6261_8) (ticket_bound (by decide) verify6261_9) (ticket_bound (by decide) verify6261_10) (ticket_bound (by decide) verify6261_11) (ticket_bound (by decide) verify6261_12) (ticket_bound (by decide) verify6261_13) (ticket_bound (by decide) verify6261_14) (ticket_bound (by decide) verify6261_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front6261_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 243501097320000 := by apply early_test; decide +kernel

theorem front6261_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 169010389795000 := by apply early_test; decide +kernel

theorem front6261_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 45833745815000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 45833745815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 134024735490000 := by apply early_test; decide +kernel

theorem front6261_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 36456904005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 36456904005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 28103275365000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 28103275365000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 4967132505000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 4967132505000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 114638568442500 := by apply early_test; decide +kernel

theorem front6261_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 29312460892500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 29312460892500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 22571710867500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 22571710867500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3870359977500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3870359977500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 20918577022500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 20918577022500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3578175712500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3578175712500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 2789968447500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 2789968447500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 364148797500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 364148797500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6261_0_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,4,4⟩) [] [] ≤ 247854620520000 := by apply early_test; decide +kernel

theorem front6261_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 240874344360000 := by apply early_test; decide +kernel

theorem front6261_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 241088758560000 := by apply early_test; decide +kernel

theorem front6261_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 243286683120000 := by apply early_test; decide +kernel

theorem early4468 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 859941250455000 := by
  have t := stage_sum front6261_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6261_1_0_any (front6261_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6261_2_0_any (front6261_2_1_any none) (front6261_2_2_any none) (front6261_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6261_3_0_any (front6261_3_1_any none) (front6261_3_2_any none) (front6261_3_3_any none) (front6261_3_4_any none) (front6261_3_5_any none) (front6261_3_6_any none) (front6261_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4468 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17680386684221776357307762500 ⟨1,2,3,4⟩ none none none :=
  strict_of early4468 (by decide +kernel)
theorem dead4468 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,2,3,4⟩ none none none :=
  certified good6261 later6261 strict4468

theorem early6261 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ none none none ≤ 864294773655000 := by
  have t := stage_sum front6261_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6261_1_0_any (front6261_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6261_2_0_any (front6261_2_1_any none) (front6261_2_2_any none) (front6261_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6261_3_0_any (front6261_3_1_any none) (front6261_3_2_any none) (front6261_3_3_any none) (front6261_3_4_any none) (front6261_3_5_any none) (front6261_3_6_any none) (front6261_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6261 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17680386684221776357307762500 ⟨1,1,4,4⟩ none none none :=
  strict_of early6261 (by decide +kernel)
theorem dead6261 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,1,4,4⟩ none none none :=
  certified good6261 later6261 strict6261

theorem early6869 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 857314497495000 := by
  have t := stage_sum front6261_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6261_1_0_any (front6261_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6261_2_0_any (front6261_2_1_any none) (front6261_2_2_any none) (front6261_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6261_3_0_any (front6261_3_1_any none) (front6261_3_2_any none) (front6261_3_3_any none) (front6261_3_4_any none) (front6261_3_5_any none) (front6261_3_6_any none) (front6261_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6869 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17680386684221776357307762500 ⟨2,1,4,3⟩ none none none :=
  strict_of early6869 (by decide +kernel)
theorem dead6869 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨2,1,4,3⟩ none none none :=
  certified good6261 later6261 strict6869

theorem early9291 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 857528911695000 := by
  have t := stage_sum front6261_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6261_1_0_any (front6261_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6261_2_0_any (front6261_2_1_any none) (front6261_2_2_any none) (front6261_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6261_3_0_any (front6261_3_1_any none) (front6261_3_2_any none) (front6261_3_3_any none) (front6261_3_4_any none) (front6261_3_5_any none) (front6261_3_6_any none) (front6261_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9291 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17680386684221776357307762500 ⟨2,1,3,4⟩ none none none :=
  strict_of early9291 (by decide +kernel)
theorem dead9291 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨2,1,3,4⟩ none none none :=
  certified good6261 later6261 strict9291

theorem early13541 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 859726836255000 := by
  have t := stage_sum front6261_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6261_1_0_any (front6261_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6261_2_0_any (front6261_2_1_any none) (front6261_2_2_any none) (front6261_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨79893,90000,64944,65483⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6261_3_0_any (front6261_3_1_any none) (front6261_3_2_any none) (front6261_3_3_any none) (front6261_3_4_any none) (front6261_3_5_any none) (front6261_3_6_any none) (front6261_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13541 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨79893,90000,64944,65483⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17680386684221776357307762500 ⟨1,2,4,3⟩ none none none :=
  strict_of early13541 (by decide +kernel)
theorem dead13541 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,2,4,3⟩ none none none :=
  certified good6261 later6261 strict13541

end NDCSGeneral.Q3.Eleven
