import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes4297

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good4297 : good (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later4297 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 201458766531292490951738795000 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify4297_0) (ticket_bound (by decide) verify4297_1) (ticket_bound (by decide) verify4297_2) (ticket_bound (by decide) verify4297_3) (ticket_bound (by decide) verify4297_4) (ticket_bound (by decide) verify4297_5) (ticket_bound (by decide) verify4297_6) (ticket_bound (by decide) verify4297_7) (ticket_bound (by decide) verify4297_8) (ticket_bound (by decide) verify4297_9) (ticket_bound (by decide) verify4297_10) (ticket_bound (by decide) verify4297_11) (ticket_bound (by decide) verify4297_12) (ticket_bound (by decide) verify4297_13) (ticket_bound (by decide) verify4297_14) (ticket_bound (by decide) verify4297_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front4297_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 2847148458700000 := by apply early_test; decide +kernel

theorem front4297_1_0_4411 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 2648645415585000 := by apply early_test; decide +kernel

theorem front4297_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 639301479375000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 639301479375000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1559205296455000 := by apply early_test; decide +kernel

theorem front4297_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 424482332745000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 424482332745000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 281881259605000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 281881259605000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 49938636875000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 49938636875000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1308475587087500 := by apply early_test; decide +kernel

theorem front4297_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 341216705232500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 341216705232500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 226191977302500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 226191977302500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 38913282217500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 38913282217500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 242101227867500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 242101227867500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 41586711092500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 41586711092500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 28168011162500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 28168011162500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3662479717500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3662479717500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4297_1_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 2590703211265000 := by apply early_test; decide +kernel

theorem early4297 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none ≤ 10680918861020000 := by
  have t := stage_sum front4297_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front4297_1_0_4411 (front4297_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4297_2_0_any (front4297_2_1_any none) (front4297_2_2_any none) (front4297_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4297_3_0_any (front4297_3_1_any none) (front4297_3_2_any none) (front4297_3_3_any none) (front4297_3_4_any none) (front4297_3_5_any none) (front4297_3_6_any none) (front4297_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4297 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 201458766531292490951738795000 ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early4297 (by decide +kernel)
theorem dead4297 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good4297 later4297 strict4297

theorem early6501 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none ≤ 10622976656700000 := by
  have t := stage_sum front4297_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front4297_1_0_3511 (front4297_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4297_2_0_any (front4297_2_1_any none) (front4297_2_2_any none) (front4297_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨806832,1120000,602160,665665⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4297_3_0_any (front4297_3_1_any none) (front4297_3_2_any none) (front4297_3_3_any none) (front4297_3_4_any none) (front4297_3_5_any none) (front4297_3_6_any none) (front4297_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6501 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨806832,1120000,602160,665665⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 201458766531292490951738795000 ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early6501 (by decide +kernel)
theorem dead6501 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good4297 later4297 strict6501

end NDCSGeneral.Q3.Eleven
