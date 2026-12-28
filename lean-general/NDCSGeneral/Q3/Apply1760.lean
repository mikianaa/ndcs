import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1760

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1760 : good (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1760 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 1904221211076645736504573125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1760_0) (ticket_bound (by decide) verify1760_1) (ticket_bound (by decide) verify1760_2) (ticket_bound (by decide) verify1760_3) (ticket_bound (by decide) verify1760_4) (ticket_bound (by decide) verify1760_5) (ticket_bound (by decide) verify1760_6) (ticket_bound (by decide) verify1760_7) (ticket_bound (by decide) verify1760_8) (ticket_bound (by decide) verify1760_9) (ticket_bound (by decide) verify1760_10) (ticket_bound (by decide) verify1760_11) (ticket_bound (by decide) verify1760_12) (ticket_bound (by decide) verify1760_13) (ticket_bound (by decide) verify1760_14) (ticket_bound (by decide) verify1760_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1760_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 26916420960000 := by apply early_test; decide +kernel

theorem front1760_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 18761541955000 := by apply early_test; decide +kernel

theorem front1760_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 4587984310000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 4587984310000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 14956760055000 := by apply early_test; decide +kernel

theorem front1760_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 3691153815000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 3691153815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 2963592065000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 2963592065000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 497886565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 497886565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 12686813927500 := by apply early_test; decide +kernel

theorem front1760_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 2926556647500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 2926556647500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 2384896212500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 2384896212500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 387889712500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 387889712500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 2210567267500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 2210567267500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 358602267500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 358602267500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 292948872500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 292948872500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 36440372500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 36440372500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1760_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 26610380160000 := by apply early_test; decide +kernel

theorem front1760_0_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,1,3,3⟩) [] [] ≤ 26602795440000 := by apply early_test; decide +kernel

theorem front1760_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 26160627480000 := by apply early_test; decide +kernel

theorem front1760_0_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,3,3⟩) [] [] ≤ 25856628720000 := by apply early_test; decide +kernel

theorem front1760_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 25713261600000 := by apply early_test; decide +kernel

theorem front1760_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 25709814000000 := by apply early_test; decide +kernel

theorem early1760 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 93660055005000 := by
  have t := stage_sum front1760_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1760 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨3,3,1,3⟩ none none none :=
  strict_of early1760 (by decide +kernel)
theorem dead1760 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,3,1,3⟩ none none none :=
  certified good1760 later1760 strict1760

theorem early2950 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 93354014205000 := by
  have t := stage_sum front1760_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2950 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨1,3,3,3⟩ none none none :=
  strict_of early2950 (by decide +kernel)
theorem dead2950 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨1,3,3,3⟩ none none none :=
  certified good1760 later1760 strict2950

theorem early2982 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,1,3,3⟩ none none none ≤ 93346429485000 := by
  have t := stage_sum front1760_0_0_3133 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2982 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨3,1,3,3⟩ none none none :=
  strict_of early2982 (by decide +kernel)
theorem dead2982 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,1,3,3⟩ none none none :=
  certified good1760 later1760 strict2982

theorem early4673 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 92904261525000 := by
  have t := stage_sum front1760_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4673 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨2,4,2,2⟩ none none none :=
  strict_of early4673 (by decide +kernel)
theorem dead4673 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨2,4,2,2⟩ none none none :=
  certified good1760 later1760 strict4673

theorem early5932 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,3,3⟩ none none none ≤ 92600262765000 := by
  have t := stage_sum front1760_0_0_2233 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5932 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨2,2,3,3⟩ none none none :=
  strict_of early5932 (by decide +kernel)
theorem dead5932 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨2,2,3,3⟩ none none none :=
  certified good1760 later1760 strict5932

theorem early6572 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 92456895645000 := by
  have t := stage_sum front1760_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6572 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨2,3,2,3⟩ none none none :=
  strict_of early6572 (by decide +kernel)
theorem dead6572 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨2,3,2,3⟩ none none none :=
  certified good1760 later1760 strict6572

theorem early6587 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 92453448045000 := by
  have t := stage_sum front1760_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1760_1_0_any (front1760_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1760_2_0_any (front1760_2_1_any none) (front1760_2_2_any none) (front1760_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨8900,8913,7272,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1760_3_0_any (front1760_3_1_any none) (front1760_3_2_any none) (front1760_3_3_any none) (front1760_3_4_any none) (front1760_3_5_any none) (front1760_3_6_any none) (front1760_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6587 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨8900,8913,7272,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1904221211076645736504573125 ⟨3,2,2,3⟩ none none none :=
  strict_of early6587 (by decide +kernel)
theorem dead6587 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,2,2,3⟩ none none none :=
  certified good1760 later1760 strict6587

end NDCSGeneral.Q3.Eleven
