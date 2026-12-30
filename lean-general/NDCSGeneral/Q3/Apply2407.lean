import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2407

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2407 : good (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2407 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 101486426646765181080748961250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2407_0) (ticket_bound (by decide) verify2407_1) (ticket_bound (by decide) verify2407_2) (ticket_bound (by decide) verify2407_3) (ticket_bound (by decide) verify2407_4) (ticket_bound (by decide) verify2407_5) (ticket_bound (by decide) verify2407_6) (ticket_bound (by decide) verify2407_7) (ticket_bound (by decide) verify2407_8) (ticket_bound (by decide) verify2407_9) (ticket_bound (by decide) verify2407_10) (ticket_bound (by decide) verify2407_11) (ticket_bound (by decide) verify2407_12) (ticket_bound (by decide) verify2407_13) (ticket_bound (by decide) verify2407_14) (ticket_bound (by decide) verify2407_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2407_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1423574229350000 := by apply early_test; decide +kernel

theorem front2407_1_0_4312 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩) [] [13] ≤ 1267217474120000 := by apply early_test; decide +kernel

theorem front2407_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 301278015740000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 301278015740000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 777974018095000 := by apply early_test; decide +kernel

theorem front2407_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 212940798185000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 212940798185000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 150729089935000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 150729089935000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 26598847105000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 26598847105000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 659280869467500 := by apply early_test; decide +kernel

theorem front2407_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 171120887772500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 171120887772500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 120920986327500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 120920986327500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 20721428672500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 20721428672500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 121390318567500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 121390318567500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 20812032952500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 20812032952500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 14772919587500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 14772919587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1945771892500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1945771892500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2407_1_0_4321 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩) [] [13] ≤ 1266916396980000 := by apply early_test; decide +kernel

theorem front2407_1_0_3412 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩) [] [13] ≤ 1225605171960000 := by apply early_test; decide +kernel

theorem front2407_1_0_3421 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩) [] [13] ≤ 1225304094820000 := by apply early_test; decide +kernel

theorem front2407_1_0_4222 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩) [] [13] ≤ 1177467906680000 := by apply early_test; decide +kernel

theorem front2407_1_0_3331 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩) [] [13] ≤ 1118904988500000 := by apply early_test; decide +kernel

theorem front2407_1_0_3313 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩) [] [13] ≤ 1113749270660000 := by apply early_test; decide +kernel

theorem early2407 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none ≤ 5291277687770000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩)) front2407_1_0_4312 (front2407_1_1_any (some ⟨4,3,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2407 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  strict_of early2407 (by decide +kernel)
theorem dead2407 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  certified good2407 later2407 strict2407

theorem early2427 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none ≤ 5290976610630000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩)) front2407_1_0_4321 (front2407_1_1_any (some ⟨4,3,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2427 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  strict_of early2427 (by decide +kernel)
theorem dead2427 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  certified good2407 later2407 strict2427

theorem early5390 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none ≤ 5249665385610000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩)) front2407_1_0_3412 (front2407_1_1_any (some ⟨3,4,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5390 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  strict_of early5390 (by decide +kernel)
theorem dead5390 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  certified good2407 later2407 strict5390

theorem early5409 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none ≤ 5249364308470000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩)) front2407_1_0_3421 (front2407_1_1_any (some ⟨3,4,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5409 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  strict_of early5409 (by decide +kernel)
theorem dead5409 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  certified good2407 later2407 strict5409

theorem early9132 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none ≤ 5201528120330000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩)) front2407_1_0_4222 (front2407_1_1_any (some ⟨4,2,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9132 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  strict_of early9132 (by decide +kernel)
theorem dead9132 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  certified good2407 later2407 strict9132

theorem early13210 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none ≤ 5142965202150000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩)) front2407_1_0_3331 (front2407_1_1_any (some ⟨3,3,3,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13210 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  strict_of early13210 (by decide +kernel)
theorem dead13210 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  certified good2407 later2407 strict13210

theorem early13501 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none ≤ 5137809484310000 := by
  have t := stage_sum front2407_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩)) front2407_1_0_3313 (front2407_1_1_any (some ⟨3,3,1,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2407_2_0_any (front2407_2_1_any none) (front2407_2_2_any none) (front2407_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨403416,520000,324240,358435⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2407_3_0_any (front2407_3_1_any none) (front2407_3_2_any none) (front2407_3_3_any none) (front2407_3_4_any none) (front2407_3_5_any none) (front2407_3_6_any none) (front2407_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13501 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨403416,520000,324240,358435⟩ (four ⟨20,20,31,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 101486426646765181080748961250 ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  strict_of early13501 (by decide +kernel)
theorem dead13501 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  certified good2407 later2407 strict13501

end NDCSGeneral.Q3.Eleven
