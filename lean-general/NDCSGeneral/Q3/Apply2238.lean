import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2238

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2238 : good (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2238 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 636593951246185690198995660000 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2238_0) (ticket_bound (by decide) verify2238_1) (ticket_bound (by decide) verify2238_2) (ticket_bound (by decide) verify2238_3) (ticket_bound (by decide) verify2238_4) (ticket_bound (by decide) verify2238_5) (ticket_bound (by decide) verify2238_6) (ticket_bound (by decide) verify2238_7) (ticket_bound (by decide) verify2238_8) (ticket_bound (by decide) verify2238_9) (ticket_bound (by decide) verify2238_10) (ticket_bound (by decide) verify2238_11) (ticket_bound (by decide) verify2238_12) (ticket_bound (by decide) verify2238_13) (ticket_bound (by decide) verify2238_14) (ticket_bound (by decide) verify2238_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2238_0_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,2,2⟩) [] [] ≤ 10439240404320000 := by apply early_test; decide +kernel

theorem front2238_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 6360155816495000 := by apply early_test; decide +kernel

theorem front2238_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1433037774220000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1433037774220000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 5099142697905000 := by apply early_test; decide +kernel

theorem front2238_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1153375058815000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1153375058815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1010018099715000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1010018099715000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 155514650455000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 155514650455000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 4313702427792500 := by apply early_test; decide +kernel

theorem front2238_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 915021409347500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 915021409347500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 812794876497500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 812794876497500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 121163126952500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 121163126952500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 753382047102500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 753382047102500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 112015206337500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 112015206337500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 99840923757500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 99840923757500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11388079572500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11388079572500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2238_0_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,2,1⟩) [] [] ≤ 10379102326320000 := by apply early_test; decide +kernel

theorem front2238_0_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 10031688602520000 := by apply early_test; decide +kernel

theorem front2238_0_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,1,2⟩) [] [] ≤ 10016158888320000 := by apply early_test; decide +kernel

theorem early2238 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,2,2⟩ none none none ≤ 32789792599285000 := by
  have t := stage_sum front2238_0_0_3322 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2238_1_0_any (front2238_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2238_2_0_any (front2238_2_1_any none) (front2238_2_2_any none) (front2238_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2238_3_0_any (front2238_3_1_any none) (front2238_3_2_any none) (front2238_3_3_any none) (front2238_3_4_any none) (front2238_3_5_any none) (front2238_3_6_any none) (front2238_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2238 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 636593951246185690198995660000 ⟨3,3,2,2⟩ none none none :=
  strict_of early2238 (by decide +kernel)
theorem dead2238 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ none none none :=
  certified good2238 later2238 strict2238

theorem early2941 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,2,1⟩ none none none ≤ 32729654521285000 := by
  have t := stage_sum front2238_0_0_4321 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2238_1_0_any (front2238_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2238_2_0_any (front2238_2_1_any none) (front2238_2_2_any none) (front2238_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2238_3_0_any (front2238_3_1_any none) (front2238_3_2_any none) (front2238_3_3_any none) (front2238_3_4_any none) (front2238_3_5_any none) (front2238_3_6_any none) (front2238_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2941 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 636593951246185690198995660000 ⟨4,3,2,1⟩ none none none :=
  strict_of early2941 (by decide +kernel)
theorem dead2941 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4,3,2,1⟩ none none none :=
  certified good2238 later2238 strict2941

theorem early7095 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 32382240797485000 := by
  have t := stage_sum front2238_0_0_5311 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2238_1_0_any (front2238_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2238_2_0_any (front2238_2_1_any none) (front2238_2_2_any none) (front2238_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2238_3_0_any (front2238_3_1_any none) (front2238_3_2_any none) (front2238_3_3_any none) (front2238_3_4_any none) (front2238_3_5_any none) (front2238_3_6_any none) (front2238_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7095 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 636593951246185690198995660000 ⟨5,3,1,1⟩ none none none :=
  strict_of early7095 (by decide +kernel)
theorem dead7095 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ none none none :=
  certified good2238 later2238 strict7095

theorem early7302 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,1,2⟩ none none none ≤ 32366711083285000 := by
  have t := stage_sum front2238_0_0_4312 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2238_1_0_any (front2238_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2238_2_0_any (front2238_2_1_any none) (front2238_2_2_any none) (front2238_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2853235,2852388,2246750,2800000⟩ (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2238_3_0_any (front2238_3_1_any none) (front2238_3_2_any none) (front2238_3_3_any none) (front2238_3_4_any none) (front2238_3_5_any none) (front2238_3_6_any none) (front2238_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7302 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2853235,2852388,2246750,2800000⟩ (four ⟨50,30,18,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 636593951246185690198995660000 ⟨4,3,1,2⟩ none none none :=
  strict_of early7302 (by decide +kernel)
theorem dead7302 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ none none none :=
  certified good2238 later2238 strict7302

end NDCSGeneral.Q3.Eleven
