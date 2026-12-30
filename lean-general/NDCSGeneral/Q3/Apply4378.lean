import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes4378

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good4378 : good (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later4378 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 6953354988266838484981677500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify4378_0) (ticket_bound (by decide) verify4378_1) (ticket_bound (by decide) verify4378_2) (ticket_bound (by decide) verify4378_3) (ticket_bound (by decide) verify4378_4) (ticket_bound (by decide) verify4378_5) (ticket_bound (by decide) verify4378_6) (ticket_bound (by decide) verify4378_7) (ticket_bound (by decide) verify4378_8) (ticket_bound (by decide) verify4378_9) (ticket_bound (by decide) verify4378_10) (ticket_bound (by decide) verify4378_11) (ticket_bound (by decide) verify4378_12) (ticket_bound (by decide) verify4378_13) (ticket_bound (by decide) verify4378_14) (ticket_bound (by decide) verify4378_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front4378_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 103714734240000 := by apply early_test; decide +kernel

theorem front4378_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 68670122235000 := by apply early_test; decide +kernel

theorem front4378_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 16156474620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 16156474620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 54542482695000 := by apply early_test; decide +kernel

theorem front4378_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 13355209605000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 13355209605000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 10908072865000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 10908072865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1748782945000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1748782945000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 46550031832500 := by apply early_test; decide +kernel

theorem front4378_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 10595737342500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 10595737342500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 8775059157500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 8775059157500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1362621767500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1362621767500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 8133407812500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 8133407812500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1259752182500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1259752182500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1075243017500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1075243017500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 128573207500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 128573207500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4378_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 102093354480000 := by apply early_test; decide +kernel

theorem front4378_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 101914795320000 := by apply early_test; decide +kernel

theorem front4378_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 101914795320000 := by apply early_test; decide +kernel

theorem early4378 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 346976305525000 := by
  have t := stage_sum front4378_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4378_1_0_any (front4378_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4378_2_0_any (front4378_2_1_any none) (front4378_2_2_any none) (front4378_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4378_3_0_any (front4378_3_1_any none) (front4378_3_2_any none) (front4378_3_3_any none) (front4378_3_4_any none) (front4378_3_5_any none) (front4378_3_6_any none) (front4378_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4378 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6953354988266838484981677500 ⟨3,4,1,2⟩ none none none :=
  strict_of early4378 (by decide +kernel)
theorem dead4378 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,4,1,2⟩ none none none :=
  certified good4378 later4378 strict4378

theorem early6190 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 345354925765000 := by
  have t := stage_sum front4378_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4378_1_0_any (front4378_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4378_2_0_any (front4378_2_1_any none) (front4378_2_2_any none) (front4378_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4378_3_0_any (front4378_3_1_any none) (front4378_3_2_any none) (front4378_3_3_any none) (front4378_3_4_any none) (front4378_3_5_any none) (front4378_3_6_any none) (front4378_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6190 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6953354988266838484981677500 ⟨3,3,1,3⟩ none none none :=
  strict_of early6190 (by decide +kernel)
theorem dead6190 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,3,1,3⟩ none none none :=
  certified good4378 later4378 strict6190

theorem early6398 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 345176366605000 := by
  have t := stage_sum front4378_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4378_1_0_any (front4378_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4378_2_0_any (front4378_2_1_any none) (front4378_2_2_any none) (front4378_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4378_3_0_any (front4378_3_1_any none) (front4378_3_2_any none) (front4378_3_3_any none) (front4378_3_4_any none) (front4378_3_5_any none) (front4378_3_6_any none) (front4378_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6398 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6953354988266838484981677500 ⟨2,3,2,3⟩ none none none :=
  strict_of early6398 (by decide +kernel)
theorem dead6398 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨2,3,2,3⟩ none none none :=
  certified good4378 later4378 strict6398

theorem early6399 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 345176366605000 := by
  have t := stage_sum front4378_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4378_1_0_any (front4378_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4378_2_0_any (front4378_2_1_any none) (front4378_2_2_any none) (front4378_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨32626,32626,24579,33000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4378_3_0_any (front4378_3_1_any none) (front4378_3_2_any none) (front4378_3_3_any none) (front4378_3_4_any none) (front4378_3_5_any none) (front4378_3_6_any none) (front4378_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6399 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨32626,32626,24579,33000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6953354988266838484981677500 ⟨3,2,2,3⟩ none none none :=
  strict_of early6399 (by decide +kernel)
theorem dead6399 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,2,2,3⟩ none none none :=
  certified good4378 later4378 strict6399

end NDCSGeneral.Q3.Eleven
