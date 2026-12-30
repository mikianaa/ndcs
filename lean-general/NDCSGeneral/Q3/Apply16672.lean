import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes16672

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good16672 : good (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later16672 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨355328793,429120000,227805440,270517104⟩ (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 80311067702924452211975715235000 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨355328793,429120000,227805440,270517104⟩ (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify16672_0) (ticket_bound (by decide) verify16672_1) (ticket_bound (by decide) verify16672_2) (ticket_bound (by decide) verify16672_3) (ticket_bound (by decide) verify16672_4) (ticket_bound (by decide) verify16672_5) (ticket_bound (by decide) verify16672_6) (ticket_bound (by decide) verify16672_7) (ticket_bound (by decide) verify16672_8) (ticket_bound (by decide) verify16672_9) (ticket_bound (by decide) verify16672_10) (ticket_bound (by decide) verify16672_11) (ticket_bound (by decide) verify16672_12) (ticket_bound (by decide) verify16672_13) (ticket_bound (by decide) verify16672_14) (ticket_bound (by decide) verify16672_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front16672_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1184064913986032000 := by apply early_test; decide +kernel

theorem front16672_1_0_5311 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 903538206112113000 := by apply early_test; decide +kernel

theorem front16672_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 278490245372248000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 278490245372248000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 612450604771680000 := by apply early_test; decide +kernel

theorem front16672_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 179408432462492000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 179408432462492000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 108875758617930000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 108875758617930000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 20013971302010000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 20013971302010000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 528886958927770500 := by apply early_test; decide +kernel

theorem front16672_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 144091844935250500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 144091844935250500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 87907183626112500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 87907183626112500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 15592841710892500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 15592841710892500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 98189055286042500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 98189055286042500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 17450598491138500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 17450598491138500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 11066293291912500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 11066293291912500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front16672_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1465332556532500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1465332556532500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early16672 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨355328793,429120000,227805440,270517104⟩ (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none ≤ 4191492241450157000 := by
  have t := stage_sum front16672_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front16672_1_0_5311 (front16672_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front16672_2_0_any (front16672_2_1_any none) (front16672_2_2_any none) (front16672_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨355328793,429120000,227805440,270517104⟩ (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front16672_3_0_any (front16672_3_1_any none) (front16672_3_2_any none) (front16672_3_3_any none) (front16672_3_4_any none) (front16672_3_5_any none) (front16672_3_6_any none) (front16672_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16672 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨355328793,429120000,227805440,270517104⟩ (four ⟨20,20,31,50⟩ ⟨42,54,21,21⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 80311067702924452211975715235000 ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early16672 (by decide +kernel)
theorem dead16672 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good16672 later16672 strict16672

end NDCSGeneral.Q3.Eleven
