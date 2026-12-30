import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes11064

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good11064 : good (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later11064 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨378320,400000,320045,267784⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 80151218346772188988576086250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨378320,400000,320045,267784⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify11064_0) (ticket_bound (by decide) verify11064_1) (ticket_bound (by decide) verify11064_2) (ticket_bound (by decide) verify11064_3) (ticket_bound (by decide) verify11064_4) (ticket_bound (by decide) verify11064_5) (ticket_bound (by decide) verify11064_6) (ticket_bound (by decide) verify11064_7) (ticket_bound (by decide) verify11064_8) (ticket_bound (by decide) verify11064_9) (ticket_bound (by decide) verify11064_10) (ticket_bound (by decide) verify11064_11) (ticket_bound (by decide) verify11064_12) (ticket_bound (by decide) verify11064_13) (ticket_bound (by decide) verify11064_14) (ticket_bound (by decide) verify11064_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front11064_0_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 1139255203320000 := by apply early_test; decide +kernel

theorem front11064_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 760992932635000 := by apply early_test; decide +kernel

theorem front11064_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 215566835445000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 215566835445000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 599464619135000 := by apply early_test; decide +kernel

theorem front11064_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 172589964025000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 172589964025000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 126372524385000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 126372524385000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 23092195055000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 23092195055000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 514957183567500 := by apply early_test; decide +kernel

theorem front11064_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 138455466632500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 138455466632500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 101471116012500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 101471116012500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 17985621147500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 17985621147500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 94037438107500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 94037438107500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 16627256732500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 16627256732500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 12543459552500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 12543459552500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11064_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1685248167500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1685248167500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early11064 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨378320,400000,320045,267784⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ none none none ≤ 3935097063920000 := by
  have t := stage_sum front11064_0_0_1153 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front11064_1_0_any (front11064_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front11064_2_0_any (front11064_2_1_any none) (front11064_2_2_any none) (front11064_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨378320,400000,320045,267784⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front11064_3_0_any (front11064_3_1_any none) (front11064_3_2_any none) (front11064_3_3_any none) (front11064_3_4_any none) (front11064_3_5_any none) (front11064_3_6_any none) (front11064_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11064 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨378320,400000,320045,267784⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 80151218346772188988576086250 ⟨1,1,5,3⟩ none none none :=
  strict_of early11064 (by decide +kernel)
theorem dead11064 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ none none none :=
  certified good11064 later11064 strict11064

end NDCSGeneral.Q3.Eleven
