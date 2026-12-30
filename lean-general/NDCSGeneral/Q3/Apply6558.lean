import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes6558

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good6558 : good (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later6558 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 4399620198589635739001260000 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify6558_0) (ticket_bound (by decide) verify6558_1) (ticket_bound (by decide) verify6558_2) (ticket_bound (by decide) verify6558_3) (ticket_bound (by decide) verify6558_4) (ticket_bound (by decide) verify6558_5) (ticket_bound (by decide) verify6558_6) (ticket_bound (by decide) verify6558_7) (ticket_bound (by decide) verify6558_8) (ticket_bound (by decide) verify6558_9) (ticket_bound (by decide) verify6558_10) (ticket_bound (by decide) verify6558_11) (ticket_bound (by decide) verify6558_12) (ticket_bound (by decide) verify6558_13) (ticket_bound (by decide) verify6558_14) (ticket_bound (by decide) verify6558_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front6558_0_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,4,4⟩) [] [] ≤ 61638606120000 := by apply early_test; decide +kernel

theorem front6558_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 42049976085000 := by apply early_test; decide +kernel

theorem front6558_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 11397962290000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 11397962290000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 33452411895000 := by apply early_test; decide +kernel

theorem front6558_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 9065945640000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 9065945640000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 6988517250000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 6988517250000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1235146730000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1235146730000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 28510185075000 := by apply early_test; decide +kernel

theorem front6558_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 7289255295000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 7289255295000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 5612925525000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 5612925525000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 962419945000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 962419945000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 5201836275000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 5201836275000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 889764255000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 889764255000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 693045285000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 693045285000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 90551665000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 90551665000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6558_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 59893537080000 := by apply early_test; decide +kernel

theorem front6558_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 59836651680000 := by apply early_test; decide +kernel

theorem front6558_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 60585231720000 := by apply early_test; decide +kernel

theorem front6558_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 60528346320000 := by apply early_test; decide +kernel

theorem early6558 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ none none none ≤ 215078549330000 := by
  have t := stage_sum front6558_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6558_1_0_any (front6558_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6558_2_0_any (front6558_2_1_any none) (front6558_2_2_any none) (front6558_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6558_3_0_any (front6558_3_1_any none) (front6558_3_2_any none) (front6558_3_3_any none) (front6558_3_4_any none) (front6558_3_5_any none) (front6558_3_6_any none) (front6558_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6558 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4399620198589635739001260000 ⟨1,1,4,4⟩ none none none :=
  strict_of early6558 (by decide +kernel)
theorem dead6558 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨1,1,4,4⟩ none none none :=
  certified good6558 later6558 strict6558

theorem early7147 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 213333480290000 := by
  have t := stage_sum front6558_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6558_1_0_any (front6558_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6558_2_0_any (front6558_2_1_any none) (front6558_2_2_any none) (front6558_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6558_3_0_any (front6558_3_1_any none) (front6558_3_2_any none) (front6558_3_3_any none) (front6558_3_4_any none) (front6558_3_5_any none) (front6558_3_6_any none) (front6558_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7147 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4399620198589635739001260000 ⟨2,1,3,4⟩ none none none :=
  strict_of early7147 (by decide +kernel)
theorem dead7147 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨2,1,3,4⟩ none none none :=
  certified good6558 later6558 strict7147

theorem early7202 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 213276594890000 := by
  have t := stage_sum front6558_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6558_1_0_any (front6558_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6558_2_0_any (front6558_2_1_any none) (front6558_2_2_any none) (front6558_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6558_3_0_any (front6558_3_1_any none) (front6558_3_2_any none) (front6558_3_3_any none) (front6558_3_4_any none) (front6558_3_5_any none) (front6558_3_6_any none) (front6558_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7202 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4399620198589635739001260000 ⟨2,1,4,3⟩ none none none :=
  strict_of early7202 (by decide +kernel)
theorem dead7202 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨2,1,4,3⟩ none none none :=
  certified good6558 later6558 strict7202

theorem early12988 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 214025174930000 := by
  have t := stage_sum front6558_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6558_1_0_any (front6558_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6558_2_0_any (front6558_2_1_any none) (front6558_2_2_any none) (front6558_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6558_3_0_any (front6558_3_1_any none) (front6558_3_2_any none) (front6558_3_3_any none) (front6558_3_4_any none) (front6558_3_5_any none) (front6558_3_6_any none) (front6558_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12988 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4399620198589635739001260000 ⟨1,2,3,4⟩ none none none :=
  strict_of early12988 (by decide +kernel)
theorem dead12988 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨1,2,3,4⟩ none none none :=
  certified good6558 later6558 strict12988

theorem early13605 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 213968289530000 := by
  have t := stage_sum front6558_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6558_1_0_any (front6558_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6558_2_0_any (front6558_2_1_any none) (front6558_2_2_any none) (front6558_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨19602,22500,16148,16291⟩ (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6558_3_0_any (front6558_3_1_any none) (front6558_3_2_any none) (front6558_3_3_any none) (front6558_3_4_any none) (front6558_3_5_any none) (front6558_3_6_any none) (front6558_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13605 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨19602,22500,16148,16291⟩ (four ⟨20,20,40,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4399620198589635739001260000 ⟨1,2,4,3⟩ none none none :=
  strict_of early13605 (by decide +kernel)
theorem dead13605 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨1,2,4,3⟩ none none none :=
  certified good6558 later6558 strict13605

end NDCSGeneral.Q3.Eleven
