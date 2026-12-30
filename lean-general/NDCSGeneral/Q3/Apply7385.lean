import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7385

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7385 : good (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7385 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 2966478690113700515746729232500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7385_0) (ticket_bound (by decide) verify7385_1) (ticket_bound (by decide) verify7385_2) (ticket_bound (by decide) verify7385_3) (ticket_bound (by decide) verify7385_4) (ticket_bound (by decide) verify7385_5) (ticket_bound (by decide) verify7385_6) (ticket_bound (by decide) verify7385_7) (ticket_bound (by decide) verify7385_8) (ticket_bound (by decide) verify7385_9) (ticket_bound (by decide) verify7385_10) (ticket_bound (by decide) verify7385_11) (ticket_bound (by decide) verify7385_12) (ticket_bound (by decide) verify7385_13) (ticket_bound (by decide) verify7385_14) (ticket_bound (by decide) verify7385_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7385_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 41697983418000000 := by apply early_test; decide +kernel

theorem front7385_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 29730261958410000 := by apply early_test; decide +kernel

theorem front7385_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 7194992137710000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 7194992137710000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 23692277176780000 := by apply early_test; decide +kernel

theorem front7385_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 5704649840050000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 5704649840050000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 4621715476845000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 4621715476845000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 776614521125000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 776614521125000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 19938629374175000 := by apply early_test; decide +kernel

theorem front7385_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 4556277062460000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 4556277062460000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 3712149394800000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 3712149394800000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 604998254005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 604998254005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 3440283778515000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 3440283778515000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 559315046880000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 559315046880000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 449761999380000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 449761999380000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 56799768505000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 56799768505000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7385_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 41440303296600000 := by apply early_test; decide +kernel

theorem front7385_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 40942291350480000 := by apply early_test; decide +kernel

theorem early7385 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 146736709207640000 := by
  have t := stage_sum front7385_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7385_1_0_any (front7385_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7385_2_0_any (front7385_2_1_any none) (front7385_2_2_any none) (front7385_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7385_3_0_any (front7385_3_1_any none) (front7385_3_2_any none) (front7385_3_3_any none) (front7385_3_4_any none) (front7385_3_5_any none) (front7385_3_6_any none) (front7385_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7385 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 2966478690113700515746729232500 ⟨2,1,3,4⟩ none none none :=
  strict_of early7385 (by decide +kernel)
theorem dead7385 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨2,1,3,4⟩ none none none :=
  certified good7385 later7385 strict7385

theorem early8019 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 146479029086240000 := by
  have t := stage_sum front7385_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7385_1_0_any (front7385_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7385_2_0_any (front7385_2_1_any none) (front7385_2_2_any none) (front7385_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7385_3_0_any (front7385_3_1_any none) (front7385_3_2_any none) (front7385_3_3_any none) (front7385_3_4_any none) (front7385_3_5_any none) (front7385_3_6_any none) (front7385_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8019 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 2966478690113700515746729232500 ⟨1,2,3,4⟩ none none none :=
  strict_of early8019 (by decide +kernel)
theorem dead8019 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,2,3,4⟩ none none none :=
  certified good7385 later7385 strict8019

theorem early9337 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 145981017140120000 := by
  have t := stage_sum front7385_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7385_1_0_any (front7385_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7385_2_0_any (front7385_2_1_any none) (front7385_2_2_any none) (front7385_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨13279575,13415040,11577384,15200000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7385_3_0_any (front7385_3_1_any none) (front7385_3_2_any none) (front7385_3_3_any none) (front7385_3_4_any none) (front7385_3_5_any none) (front7385_3_6_any none) (front7385_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9337 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨13279575,13415040,11577384,15200000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 2966478690113700515746729232500 ⟨2,2,2,4⟩ none none none :=
  strict_of early9337 (by decide +kernel)
theorem dead9337 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨2,2,2,4⟩ none none none :=
  certified good7385 later7385 strict9337

end NDCSGeneral.Q3.Eleven
