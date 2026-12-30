import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2219

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2219 : good (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2219 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 267293949497124230222074326250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2219_0) (ticket_bound (by decide) verify2219_1) (ticket_bound (by decide) verify2219_2) (ticket_bound (by decide) verify2219_3) (ticket_bound (by decide) verify2219_4) (ticket_bound (by decide) verify2219_5) (ticket_bound (by decide) verify2219_6) (ticket_bound (by decide) verify2219_7) (ticket_bound (by decide) verify2219_8) (ticket_bound (by decide) verify2219_9) (ticket_bound (by decide) verify2219_10) (ticket_bound (by decide) verify2219_11) (ticket_bound (by decide) verify2219_12) (ticket_bound (by decide) verify2219_13) (ticket_bound (by decide) verify2219_14) (ticket_bound (by decide) verify2219_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2219_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 4202896230000000 := by apply early_test; decide +kernel

theorem front2219_1_0_3511 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 2648948393325000 := by apply early_test; decide +kernel

theorem front2219_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 641678834940000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 641678834940000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 2114578016465000 := by apply early_test; decide +kernel

theorem front2219_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 527940856755000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 527940856755000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 414294878235000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 414294878235000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 65559125635000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 65559125635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1791765663032500 := by apply early_test; decide +kernel

theorem front2219_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 419447907292500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 419447907292500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 332795544107500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 332795544107500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 51084424327500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 51084424327500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 308425257152500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 308425257152500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 47228005172500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 47228005172500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 40352100647500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 40352100647500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 4919975767500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 4919975767500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2219_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 4143426959880000 := by apply early_test; decide +kernel

theorem front2219_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 2650457301765000 := by apply early_test; decide +kernel

theorem front2219_1_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 2551909582885000 := by apply early_test; decide +kernel

theorem front2219_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 2650457301765000 := by apply early_test; decide +kernel

theorem front2219_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 4019186143440000 := by apply early_test; decide +kernel

theorem front2219_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 4015686855960000 := by apply early_test; decide +kernel

theorem front2219_1_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 2454870772445000 := by apply early_test; decide +kernel

theorem front2219_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 2649151523265000 := by apply early_test; decide +kernel

theorem front2219_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 2649804412515000 := by apply early_test; decide +kernel

theorem early1023 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none ≤ 13611915212855000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front2219_1_0_3511 (front2219_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1023 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early1023 (by decide +kernel)
theorem dead1023 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good2219 later2219 strict1023

theorem early2219 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 13553954851175000 := by
  have t := stage_sum front2219_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2219_1_0_any (front2219_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2219 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨3,4,2,1⟩ none none none :=
  strict_of early2219 (by decide +kernel)
theorem dead2219 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ none none none :=
  certified good2219 later2219 strict2219

theorem early3574 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none ≤ 13514876402415000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front2219_1_0_4411 (front2219_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3574 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early3574 (by decide +kernel)
theorem dead3574 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good2219 later2219 strict3574

theorem early4150 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none ≤ 13613424121295000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front2219_1_0_1135 (front2219_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4150 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early4150 (by decide +kernel)
theorem dead4150 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good2219 later2219 strict4150

theorem early5657 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 13429714034735000 := by
  have t := stage_sum front2219_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2219_1_0_any (front2219_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5657 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨3,4,1,2⟩ none none none :=
  strict_of early5657 (by decide +kernel)
theorem dead5657 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ none none none :=
  certified good2219 later2219 strict5657

theorem early5768 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 13426214747255000 := by
  have t := stage_sum front2219_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2219_1_0_any (front2219_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5768 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨2,4,2,2⟩ none none none :=
  strict_of early5768 (by decide +kernel)
theorem dead5768 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ none none none :=
  certified good2219 later2219 strict5768

theorem early5794 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none ≤ 13417837591975000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front2219_1_0_5311 (front2219_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5794 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early5794 (by decide +kernel)
theorem dead5794 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good2219 later2219 strict5794

theorem early8399 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none ≤ 13612118342795000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front2219_1_0_1153 (front2219_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8399 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early8399 (by decide +kernel)
theorem dead8399 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good2219 later2219 strict8399

theorem early9062 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none ≤ 13612771232045000 := by
  have t := stage_sum front2219_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front2219_1_0_1144 (front2219_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2219_2_0_any (front2219_2_1_any none) (front2219_2_2_any none) (front2219_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ (weightAt ⟨1241460,1245530,954369,1287000⟩ (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2219_3_0_any (front2219_3_1_any none) (front2219_3_2_any none) (front2219_3_3_any none) (front2219_3_4_any none) (front2219_3_5_any none) (front2219_3_6_any none) (front2219_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9062 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨1241460,1245530,954369,1287000⟩ (four ⟨39,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 267293949497124230222074326250 ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early9062 (by decide +kernel)
theorem dead9062 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good2219 later2219 strict9062

end NDCSGeneral.Q3.Eleven
