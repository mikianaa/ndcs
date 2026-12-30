import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes13159

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good13159 : good (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later13159 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨77616000,80752000,77507397,81576000⟩ (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 17390095442378019530586282061250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨77616000,80752000,77507397,81576000⟩ (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify13159_0) (ticket_bound (by decide) verify13159_1) (ticket_bound (by decide) verify13159_2) (ticket_bound (by decide) verify13159_3) (ticket_bound (by decide) verify13159_4) (ticket_bound (by decide) verify13159_5) (ticket_bound (by decide) verify13159_6) (ticket_bound (by decide) verify13159_7) (ticket_bound (by decide) verify13159_8) (ticket_bound (by decide) verify13159_9) (ticket_bound (by decide) verify13159_10) (ticket_bound (by decide) verify13159_11) (ticket_bound (by decide) verify13159_12) (ticket_bound (by decide) verify13159_13) (ticket_bound (by decide) verify13159_14) (ticket_bound (by decide) verify13159_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front13159_0_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 245572084244760000 := by apply early_test; decide +kernel

theorem front13159_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 174095613045055000 := by apply early_test; decide +kernel

theorem front13159_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 45159859709705000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 45159859709705000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 135033196063485000 := by apply early_test; decide +kernel

theorem front13159_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 35530455848285000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 35530455848285000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 26774328531365000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 26774328531365000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 4874644824315000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 4874644824315000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 113238766720117500 := by apply early_test; decide +kernel

theorem front13159_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 28589770751042500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 28589770751042500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 21541438801622500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 21541438801622500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3796192788977500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3796192788977500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 19966478299777500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 19966478299777500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3509448975782500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3509448975782500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 2641912779482500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 2641912779482500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13159_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 355267030637500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 355267030637500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early13159 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨77616000,80752000,77507397,81576000⟩ (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ none none none ≤ 860679458414410000 := by
  have t := stage_sum front13159_0_0_1153 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front13159_1_0_any (front13159_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front13159_2_0_any (front13159_2_1_any none) (front13159_2_2_any none) (front13159_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨77616000,80752000,77507397,81576000⟩ (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front13159_3_0_any (front13159_3_1_any none) (front13159_3_2_any none) (front13159_3_3_any none) (front13159_3_4_any none) (front13159_3_5_any none) (front13159_3_6_any none) (front13159_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13159 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨77616000,80752000,77507397,81576000⟩ (four ⟨27,31,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17390095442378019530586282061250 ⟨1,1,5,3⟩ none none none :=
  strict_of early13159 (by decide +kernel)
theorem dead13159 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨1,1,5,3⟩ none none none :=
  certified good13159 later13159 strict13159

end NDCSGeneral.Q3.Eleven
