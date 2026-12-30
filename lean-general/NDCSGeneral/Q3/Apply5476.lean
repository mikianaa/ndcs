import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5476

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5476 : good (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5476 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 388778946025536573478096054125 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5476_0) (ticket_bound (by decide) verify5476_1) (ticket_bound (by decide) verify5476_2) (ticket_bound (by decide) verify5476_3) (ticket_bound (by decide) verify5476_4) (ticket_bound (by decide) verify5476_5) (ticket_bound (by decide) verify5476_6) (ticket_bound (by decide) verify5476_7) (ticket_bound (by decide) verify5476_8) (ticket_bound (by decide) verify5476_9) (ticket_bound (by decide) verify5476_10) (ticket_bound (by decide) verify5476_11) (ticket_bound (by decide) verify5476_12) (ticket_bound (by decide) verify5476_13) (ticket_bound (by decide) verify5476_14) (ticket_bound (by decide) verify5476_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5476_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 5439824006344000 := by apply early_test; decide +kernel

theorem front5476_1_0_3232 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩) [] [13] ≤ 4374547284705000 := by apply early_test; decide +kernel

theorem front5476_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1130424214595000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1130424214595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 2950192386217000 := by apply early_test; decide +kernel

theorem front5476_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 820632124351000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 820632124351000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 580734168735000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 580734168735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 107662869065000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 107662869065000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 2476888940536500 := by apply early_test; decide +kernel

theorem front5476_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 658975400187500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 658975400187500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 466378355227500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 466378355227500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 83825568032500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 83825568032500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 457007199916500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 457007199916500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 79705665351500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 79705665351500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 56772947047500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 56772947047500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 7828248692500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 7828248692500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5476_1_0_2332 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩) [] [13] ≤ 4351481249505000 := by apply early_test; decide +kernel

theorem front5476_1_0_3223 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩) [] [13] ≤ 4331549056185000 := by apply early_test; decide +kernel

theorem front5476_1_0_2323 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩) [] [13] ≤ 4308483020985000 := by apply early_test; decide +kernel

theorem front5476_1_0_2242 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩) [] [13] ≤ 4252181529505000 := by apply early_test; decide +kernel

theorem front5476_1_0_3133 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩) [] [13] ≤ 4187398886775000 := by apply early_test; decide +kernel

theorem front5476_1_0_1333 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩) [] [13] ≤ 4178568787575000 := by apply early_test; decide +kernel

theorem front5476_1_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 4128438329925000 := by apply early_test; decide +kernel

theorem front5476_1_0_1144 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 4103956993045000 := by apply early_test; decide +kernel

theorem front5476_1_0_1243 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩) [] [13] ≤ 4079269067575000 := by apply early_test; decide +kernel

theorem front5476_1_0_2143 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩) [] [13] ≤ 4065033131575000 := by apply early_test; decide +kernel

theorem front5476_1_0_2224 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩) [] [13] ≤ 4000483732245000 := by apply early_test; decide +kernel

theorem front5476_1_0_2233 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩) [] [13] ≤ 3956840371575000 := by apply early_test; decide +kernel

theorem front5476_1_0_1234 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩) [] [13] ≤ 3937519948245000 := by apply early_test; decide +kernel

theorem front5476_1_0_2134 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩) [] [13] ≤ 3923284012245000 := by apply early_test; decide +kernel

theorem early5476 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none ≤ 19691399379004000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩)) front5476_1_0_3232 (front5476_1_1_any (some ⟨3,2,3,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5476 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none :=
  strict_of early5476 (by decide +kernel)
theorem dead5476 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none :=
  certified good5476 later5476 strict5476

theorem early5949 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none ≤ 19668333343804000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩)) front5476_1_0_2332 (front5476_1_1_any (some ⟨2,3,3,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5949 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none :=
  strict_of early5949 (by decide +kernel)
theorem dead5949 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none :=
  certified good5476 later5476 strict5949

theorem early6382 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none ≤ 19648401150484000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩)) front5476_1_0_3223 (front5476_1_1_any (some ⟨3,2,2,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6382 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none :=
  strict_of early6382 (by decide +kernel)
theorem dead6382 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none :=
  certified good5476 later5476 strict6382

theorem early6867 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none ≤ 19625335115284000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩)) front5476_1_0_2323 (front5476_1_1_any (some ⟨2,3,2,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6867 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none :=
  strict_of early6867 (by decide +kernel)
theorem dead6867 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none :=
  certified good5476 later5476 strict6867

theorem early8000 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none ≤ 19569033623804000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩)) front5476_1_0_2242 (front5476_1_1_any (some ⟨2,2,4,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8000 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none :=
  strict_of early8000 (by decide +kernel)
theorem dead8000 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none :=
  certified good5476 later5476 strict8000

theorem early9280 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none ≤ 19504250981074000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩)) front5476_1_0_3133 (front5476_1_1_any (some ⟨3,1,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9280 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none :=
  strict_of early9280 (by decide +kernel)
theorem dead9280 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none :=
  certified good5476 later5476 strict9280

theorem early9465 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none ≤ 19495420881874000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩)) front5476_1_0_1333 (front5476_1_1_any (some ⟨1,3,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9465 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none :=
  strict_of early9465 (by decide +kernel)
theorem dead9465 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none :=
  certified good5476 later5476 strict9465

theorem early10469 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none ≤ 19445290424224000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front5476_1_0_1135 (front5476_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10469 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early10469 (by decide +kernel)
theorem dead10469 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good5476 later5476 strict10469

theorem early10916 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none ≤ 19420809087344000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front5476_1_0_1144 (front5476_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10916 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early10916 (by decide +kernel)
theorem dead10916 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good5476 later5476 strict10916

theorem early11375 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none ≤ 19396121161874000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩)) front5476_1_0_1243 (front5476_1_1_any (some ⟨1,2,4,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11375 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none :=
  strict_of early11375 (by decide +kernel)
theorem dead11375 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none :=
  certified good5476 later5476 strict11375

theorem early11640 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none ≤ 19381885225874000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩)) front5476_1_0_2143 (front5476_1_1_any (some ⟨2,1,4,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11640 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none :=
  strict_of early11640 (by decide +kernel)
theorem dead11640 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none :=
  certified good5476 later5476 strict11640

theorem early12778 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none ≤ 19317335826544000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩)) front5476_1_0_2224 (front5476_1_1_any (some ⟨2,2,2,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12778 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none :=
  strict_of early12778 (by decide +kernel)
theorem dead12778 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none :=
  certified good5476 later5476 strict12778

theorem early13447 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none ≤ 19273692465874000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩)) front5476_1_0_2233 (front5476_1_1_any (some ⟨2,2,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13447 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none :=
  strict_of early13447 (by decide +kernel)
theorem dead13447 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none :=
  certified good5476 later5476 strict13447

theorem early13714 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none ≤ 19254372042544000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩)) front5476_1_0_1234 (front5476_1_1_any (some ⟨1,2,3,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13714 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none :=
  strict_of early13714 (by decide +kernel)
theorem dead13714 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none :=
  certified good5476 later5476 strict13714

theorem early13877 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none ≤ 19240136106544000 := by
  have t := stage_sum front5476_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩)) front5476_1_0_2134 (front5476_1_1_any (some ⟨2,1,3,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5476_2_0_any (front5476_2_1_any none) (front5476_2_2_any none) (front5476_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1429248,1920000,1225000,1505427⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5476_3_0_any (front5476_3_1_any none) (front5476_3_2_any none) (front5476_3_3_any none) (front5476_3_4_any none) (front5476_3_5_any none) (front5476_3_6_any none) (front5476_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13877 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1429248,1920000,1225000,1505427⟩ (four ⟨20,20,31,50⟩ ⟨23,23,42,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 388778946025536573478096054125 ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none :=
  strict_of early13877 (by decide +kernel)
theorem dead13877 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none :=
  certified good5476 later5476 strict13877

end NDCSGeneral.Q3.Eleven
