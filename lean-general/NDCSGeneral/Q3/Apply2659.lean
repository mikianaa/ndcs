import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2659

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2659 : good (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2659 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 6205544865404757168174214039375 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2659_0) (ticket_bound (by decide) verify2659_1) (ticket_bound (by decide) verify2659_2) (ticket_bound (by decide) verify2659_3) (ticket_bound (by decide) verify2659_4) (ticket_bound (by decide) verify2659_5) (ticket_bound (by decide) verify2659_6) (ticket_bound (by decide) verify2659_7) (ticket_bound (by decide) verify2659_8) (ticket_bound (by decide) verify2659_9) (ticket_bound (by decide) verify2659_10) (ticket_bound (by decide) verify2659_11) (ticket_bound (by decide) verify2659_12) (ticket_bound (by decide) verify2659_13) (ticket_bound (by decide) verify2659_14) (ticket_bound (by decide) verify2659_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2659_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 87355977343180000 := by apply early_test; decide +kernel

theorem front2659_1_0_4411 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 91301375101625000 := by apply early_test; decide +kernel

theorem front2659_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 19091651706985000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 19091651706985000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 50191342389165000 := by apply early_test; decide +kernel

theorem front2659_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 12355876186335000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 12355876186335000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 8702443211315000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 8702443211315000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1497148592845000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1497148592845000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 41968776109132500 := by apply early_test; decide +kernel

theorem front2659_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 9964670288847500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 9964670288847500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 6990107336937500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 6990107336937500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1166532769502500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1166532769502500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 7397743761132500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 7397743761132500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1242875333787500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1242875333787500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 847206246597500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 847206246597500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 109721998082500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 109721998082500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2659_1_0_4312 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩) [] [13] ≤ 87129756283375000 := by apply early_test; decide +kernel

theorem front2659_1_0_4321 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩) [] [13] ≤ 86985730983385000 := by apply early_test; decide +kernel

theorem early2659 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none ≤ 340183448375470000 := by
  have t := stage_sum front2659_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front2659_1_0_4411 (front2659_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2659_2_0_any (front2659_2_1_any none) (front2659_2_2_any none) (front2659_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2659_3_0_any (front2659_3_1_any none) (front2659_3_2_any none) (front2659_3_3_any none) (front2659_3_4_any none) (front2659_3_5_any none) (front2659_3_6_any none) (front2659_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2659 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6205544865404757168174214039375 ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early2659 (by decide +kernel)
theorem dead2659 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good2659 later2659 strict2659

theorem early7671 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none ≤ 336011829557220000 := by
  have t := stage_sum front2659_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩)) front2659_1_0_4312 (front2659_1_1_any (some ⟨4,3,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2659_2_0_any (front2659_2_1_any none) (front2659_2_2_any none) (front2659_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2659_3_0_any (front2659_3_1_any none) (front2659_3_2_any none) (front2659_3_3_any none) (front2659_3_4_any none) (front2659_3_5_any none) (front2659_3_6_any none) (front2659_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7671 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6205544865404757168174214039375 ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  strict_of early7671 (by decide +kernel)
theorem dead7671 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  certified good2659 later2659 strict7671

theorem early7840 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none ≤ 335867804257230000 := by
  have t := stage_sum front2659_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩)) front2659_1_0_4321 (front2659_1_1_any (some ⟨4,3,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2659_2_0_any (front2659_2_1_any none) (front2659_2_2_any none) (front2659_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨26812500,28000000,21019284,28165995⟩ (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2659_3_0_any (front2659_3_1_any none) (front2659_3_2_any none) (front2659_3_3_any none) (front2659_3_4_any none) (front2659_3_5_any none) (front2659_3_6_any none) (front2659_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7840 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨26812500,28000000,21019284,28165995⟩ (four ⟨34,31,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6205544865404757168174214039375 ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  strict_of early7840 (by decide +kernel)
theorem dead7840 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  certified good2659 later2659 strict7840

end NDCSGeneral.Q3.Eleven
