import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7963

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7963 : good (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7963 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 189235405729885126451460450625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7963_0) (ticket_bound (by decide) verify7963_1) (ticket_bound (by decide) verify7963_2) (ticket_bound (by decide) verify7963_3) (ticket_bound (by decide) verify7963_4) (ticket_bound (by decide) verify7963_5) (ticket_bound (by decide) verify7963_6) (ticket_bound (by decide) verify7963_7) (ticket_bound (by decide) verify7963_8) (ticket_bound (by decide) verify7963_9) (ticket_bound (by decide) verify7963_10) (ticket_bound (by decide) verify7963_11) (ticket_bound (by decide) verify7963_12) (ticket_bound (by decide) verify7963_13) (ticket_bound (by decide) verify7963_14) (ticket_bound (by decide) verify7963_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7963_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 2635647237600000 := by apply early_test; decide +kernel

theorem front7963_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 1897954583590000 := by apply early_test; decide +kernel

theorem front7963_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 467683221070000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 467683221070000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1510071212460000 := by apply early_test; decide +kernel

theorem front7963_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 368305128095000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 368305128095000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 291363300815000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 291363300815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 50420944555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 50420944555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1269436842525000 := by apply early_test; decide +kernel

theorem front7963_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 296287870460000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 296287870460000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 234253250360000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 234253250360000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 39273717955000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 39273717955000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 217114232665000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 217114232665000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 36307780040000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 36307780040000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 28585038020000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 28585038020000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3682462975000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3682462975000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7963_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 2619107270520000 := by apply early_test; decide +kernel

theorem front7963_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 2577598988640000 := by apply early_test; decide +kernel

theorem early7963 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 9346386823185000 := by
  have t := stage_sum front7963_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7963_1_0_any (front7963_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7963_2_0_any (front7963_2_1_any none) (front7963_2_2_any none) (front7963_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7963_3_0_any (front7963_3_1_any none) (front7963_3_2_any none) (front7963_3_3_any none) (front7963_3_4_any none) (front7963_3_5_any none) (front7963_3_6_any none) (front7963_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7963 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 189235405729885126451460450625 ⟨2,1,4,3⟩ none none none :=
  strict_of early7963 (by decide +kernel)
theorem dead7963 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨2,1,4,3⟩ none none none :=
  certified good7963 later7963 strict7963

theorem early8675 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 9329846856105000 := by
  have t := stage_sum front7963_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7963_1_0_any (front7963_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7963_2_0_any (front7963_2_1_any none) (front7963_2_2_any none) (front7963_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7963_3_0_any (front7963_3_1_any none) (front7963_3_2_any none) (front7963_3_3_any none) (front7963_3_4_any none) (front7963_3_5_any none) (front7963_3_6_any none) (front7963_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8675 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 189235405729885126451460450625 ⟨1,2,4,3⟩ none none none :=
  strict_of early8675 (by decide +kernel)
theorem dead8675 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨1,2,4,3⟩ none none none :=
  certified good7963 later7963 strict8675

theorem early10348 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 9288338574225000 := by
  have t := stage_sum front7963_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7963_1_0_any (front7963_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7963_2_0_any (front7963_2_1_any none) (front7963_2_2_any none) (front7963_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨849965,858528,784320,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7963_3_0_any (front7963_3_1_any none) (front7963_3_2_any none) (front7963_3_3_any none) (front7963_3_4_any none) (front7963_3_5_any none) (front7963_3_6_any none) (front7963_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10348 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨849965,858528,784320,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 189235405729885126451460450625 ⟨2,2,4,2⟩ none none none :=
  strict_of early10348 (by decide +kernel)
theorem dead10348 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨2,2,4,2⟩ none none none :=
  certified good7963 later7963 strict10348

end NDCSGeneral.Q3.Eleven
