import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2255

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2255 : good (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2255 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 82315329419221857028904493750 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2255_0) (ticket_bound (by decide) verify2255_1) (ticket_bound (by decide) verify2255_2) (ticket_bound (by decide) verify2255_3) (ticket_bound (by decide) verify2255_4) (ticket_bound (by decide) verify2255_5) (ticket_bound (by decide) verify2255_6) (ticket_bound (by decide) verify2255_7) (ticket_bound (by decide) verify2255_8) (ticket_bound (by decide) verify2255_9) (ticket_bound (by decide) verify2255_10) (ticket_bound (by decide) verify2255_11) (ticket_bound (by decide) verify2255_12) (ticket_bound (by decide) verify2255_13) (ticket_bound (by decide) verify2255_14) (ticket_bound (by decide) verify2255_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2255_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1348676734860000 := by apply early_test; decide +kernel

theorem front2255_1_0_3331 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩) [] [13] ≤ 1034379594755000 := by apply early_test; decide +kernel

theorem front2255_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 238375090720000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 238375090720000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 635214405930000 := by apply early_test; decide +kernel

theorem front2255_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 164242506810000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 164242506810000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 116212216410000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 116212216410000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 20982361690000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 20982361690000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 541892790285000 := by apply early_test; decide +kernel

theorem front2255_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 131469507345000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 131469507345000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 93460623225000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 93460623225000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 16333565225000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 16333565225000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 96905267205000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 96905267205000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 16091635545000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 16091635545000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 11428470465000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 11428470465000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1522486385000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1522486385000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2255_1_0_3313 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩) [] [13] ≤ 998113803050000 := by apply early_test; decide +kernel

theorem front2255_1_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 985272273180000 := by apply early_test; decide +kernel

theorem front2255_1_0_2332 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩) [] [13] ≤ 981659751930000 := by apply early_test; decide +kernel

theorem front2255_1_0_3232 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩) [] [13] ≤ 981659751930000 := by apply early_test; decide +kernel

theorem front2255_1_0_3322 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩) [] [13] ≤ 981439185090000 := by apply early_test; decide +kernel

theorem front2255_1_0_1333 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩) [] [13] ≤ 969137891930000 := by apply early_test; decide +kernel

theorem front2255_1_0_3133 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩) [] [13] ≤ 969137891930000 := by apply early_test; decide +kernel

theorem front2255_1_0_2233 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩) [] [13] ≤ 950905391930000 := by apply early_test; decide +kernel

theorem front2255_1_0_2323 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩) [] [13] ≤ 950684825090000 := by apply early_test; decide +kernel

theorem front2255_1_0_3223 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩) [] [13] ≤ 950684825090000 := by apply early_test; decide +kernel

theorem front2255_1_0_1234 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩) [] [13] ≤ 949848735680000 := by apply early_test; decide +kernel

theorem front2255_1_0_2134 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩) [] [13] ≤ 949848735680000 := by apply early_test; decide +kernel

theorem front2255_1_0_2224 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩) [] [13] ≤ 931395668840000 := by apply early_test; decide +kernel

theorem early2255 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none ≤ 4467187256855000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩)) front2255_1_0_3331 (front2255_1_1_any (some ⟨3,3,3,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2255 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  strict_of early2255 (by decide +kernel)
theorem dead2255 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  certified good2255 later2255 strict2255

theorem early5420 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none ≤ 4430921465150000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩)) front2255_1_0_3313 (front2255_1_1_any (some ⟨3,3,1,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5420 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  strict_of early5420 (by decide +kernel)
theorem dead5420 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  certified good2255 later2255 strict5420

theorem early6690 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none ≤ 4418079935280000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front2255_1_0_1135 (front2255_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6690 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early6690 (by decide +kernel)
theorem dead6690 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good2255 later2255 strict6690

theorem early7014 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none ≤ 4414467414030000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩)) front2255_1_0_2332 (front2255_1_1_any (some ⟨2,3,3,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7014 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none :=
  strict_of early7014 (by decide +kernel)
theorem dead7014 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,3,3,2⟩) none none :=
  certified good2255 later2255 strict7014

theorem early7015 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none ≤ 4414467414030000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩)) front2255_1_0_3232 (front2255_1_1_any (some ⟨3,2,3,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7015 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none :=
  strict_of early7015 (by decide +kernel)
theorem dead7015 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,2,3,2⟩) none none :=
  certified good2255 later2255 strict7015

theorem early7032 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none ≤ 4414246847190000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩)) front2255_1_0_3322 (front2255_1_1_any (some ⟨3,3,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7032 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none :=
  strict_of early7032 (by decide +kernel)
theorem dead7032 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none :=
  certified good2255 later2255 strict7032

theorem early8216 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none ≤ 4401945554030000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩)) front2255_1_0_1333 (front2255_1_1_any (some ⟨1,3,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8216 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none :=
  strict_of early8216 (by decide +kernel)
theorem dead8216 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,3,3,3⟩) none none :=
  certified good2255 later2255 strict8216

theorem early8217 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none ≤ 4401945554030000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩)) front2255_1_0_3133 (front2255_1_1_any (some ⟨3,1,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8217 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none :=
  strict_of early8217 (by decide +kernel)
theorem dead8217 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,1,3,3⟩) none none :=
  certified good2255 later2255 strict8217

theorem early9859 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none ≤ 4383713054030000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩)) front2255_1_0_2233 (front2255_1_1_any (some ⟨2,2,3,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9859 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none :=
  strict_of early9859 (by decide +kernel)
theorem dead9859 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,2,3,3⟩) none none :=
  certified good2255 later2255 strict9859

theorem early9884 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none ≤ 4383492487190000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩)) front2255_1_0_2323 (front2255_1_1_any (some ⟨2,3,2,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9884 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none :=
  strict_of early9884 (by decide +kernel)
theorem dead9884 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,3,2,3⟩) none none :=
  certified good2255 later2255 strict9884

theorem early9885 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none ≤ 4383492487190000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩)) front2255_1_0_3223 (front2255_1_1_any (some ⟨3,2,2,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9885 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none :=
  strict_of early9885 (by decide +kernel)
theorem dead9885 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,2,2,3⟩) none none :=
  certified good2255 later2255 strict9885

theorem early9960 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none ≤ 4382656397780000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩)) front2255_1_0_1234 (front2255_1_1_any (some ⟨1,2,3,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9960 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none :=
  strict_of early9960 (by decide +kernel)
theorem dead9960 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,2,3,4⟩) none none :=
  certified good2255 later2255 strict9960

theorem early9961 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none ≤ 4382656397780000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩)) front2255_1_0_2134 (front2255_1_1_any (some ⟨2,1,3,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9961 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none :=
  strict_of early9961 (by decide +kernel)
theorem dead9961 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,1,3,4⟩) none none :=
  certified good2255 later2255 strict9961

theorem early11588 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none ≤ 4364203330940000 := by
  have t := stage_sum front2255_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩)) front2255_1_0_2224 (front2255_1_1_any (some ⟨2,2,2,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2255_2_0_any (front2255_2_1_any none) (front2255_2_2_any none) (front2255_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,300000,269511,471625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2255_3_0_any (front2255_3_1_any none) (front2255_3_2_any none) (front2255_3_3_any none) (front2255_3_4_any none) (front2255_3_5_any none) (front2255_3_6_any none) (front2255_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11588 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,300000,269511,471625⟩ (four ⟨20,20,30,50⟩ ⟨30,30,30,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 82315329419221857028904493750 ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none :=
  strict_of early11588 (by decide +kernel)
theorem dead11588 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,2,2,4⟩) none none :=
  certified good2255 later2255 strict11588

end NDCSGeneral.Q3.Eleven
