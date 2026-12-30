import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes3722

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good3722 : good (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later3722 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 8726133236922571389118254375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify3722_0) (ticket_bound (by decide) verify3722_1) (ticket_bound (by decide) verify3722_2) (ticket_bound (by decide) verify3722_3) (ticket_bound (by decide) verify3722_4) (ticket_bound (by decide) verify3722_5) (ticket_bound (by decide) verify3722_6) (ticket_bound (by decide) verify3722_7) (ticket_bound (by decide) verify3722_8) (ticket_bound (by decide) verify3722_9) (ticket_bound (by decide) verify3722_10) (ticket_bound (by decide) verify3722_11) (ticket_bound (by decide) verify3722_12) (ticket_bound (by decide) verify3722_13) (ticket_bound (by decide) verify3722_14) (ticket_bound (by decide) verify3722_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front3722_0_0_3331 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,3,1⟩) [] [] ≤ 121021314960000 := by apply early_test; decide +kernel

theorem front3722_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 86791433820000 := by apply early_test; decide +kernel

theorem front3722_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 21851423620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 21851423620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 69236881750000 := by apply early_test; decide +kernel

theorem front3722_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 17222659115000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 17222659115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 13517736575000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 13517736575000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2352198455000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2352198455000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 58167055880000 := by apply early_test; decide +kernel

theorem front3722_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 13850546725000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 13850546725000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 10873560565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 10873560565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1831740200000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1831740200000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 10078399590000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 10078399590000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1693375585000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1693375585000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1331628865000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1331628865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 171364820000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 171364820000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3722_0_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,3,2⟩) [] [] ≤ 118436940960000 := by apply early_test; decide +kernel

theorem front3722_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 117963930240000 := by apply early_test; decide +kernel

theorem front3722_0_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,3,2⟩) [] [] ≤ 117107546400000 := by apply early_test; decide +kernel

theorem early3722 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,3,1⟩ none none none ≤ 429991320525000 := by
  have t := stage_sum front3722_0_0_3331 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3722_1_0_any (front3722_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3722_2_0_any (front3722_2_1_any none) (front3722_2_2_any none) (front3722_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3722_3_0_any (front3722_3_1_any none) (front3722_3_2_any none) (front3722_3_3_any none) (front3722_3_4_any none) (front3722_3_5_any none) (front3722_3_6_any none) (front3722_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3722 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8726133236922571389118254375 ⟨3,3,3,1⟩ none none none :=
  strict_of early3722 (by decide +kernel)
theorem dead3722 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨3,3,3,1⟩ none none none :=
  certified good3722 later3722 strict3722

theorem early5947 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,3,2⟩ none none none ≤ 427406946525000 := by
  have t := stage_sum front3722_0_0_2332 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3722_1_0_any (front3722_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3722_2_0_any (front3722_2_1_any none) (front3722_2_2_any none) (front3722_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3722_3_0_any (front3722_3_1_any none) (front3722_3_2_any none) (front3722_3_3_any none) (front3722_3_4_any none) (front3722_3_5_any none) (front3722_3_6_any none) (front3722_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5947 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8726133236922571389118254375 ⟨2,3,3,2⟩ none none none :=
  strict_of early5947 (by decide +kernel)
theorem dead5947 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨2,3,3,2⟩ none none none :=
  certified good3722 later3722 strict5947

theorem early6407 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 426933935805000 := by
  have t := stage_sum front3722_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3722_1_0_any (front3722_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3722_2_0_any (front3722_2_1_any none) (front3722_2_2_any none) (front3722_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3722_3_0_any (front3722_3_1_any none) (front3722_3_2_any none) (front3722_3_3_any none) (front3722_3_4_any none) (front3722_3_5_any none) (front3722_3_6_any none) (front3722_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6407 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8726133236922571389118254375 ⟨2,2,4,2⟩ none none none :=
  strict_of early6407 (by decide +kernel)
theorem dead6407 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨2,2,4,2⟩ none none none :=
  certified good3722 later3722 strict6407

theorem early7214 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,3,2⟩ none none none ≤ 426077551965000 := by
  have t := stage_sum front3722_0_0_3232 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3722_1_0_any (front3722_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3722_2_0_any (front3722_2_1_any none) (front3722_2_2_any none) (front3722_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨43745,37506,36134,40000⟩ (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3722_3_0_any (front3722_3_1_any none) (front3722_3_2_any none) (front3722_3_3_any none) (front3722_3_4_any none) (front3722_3_5_any none) (front3722_3_6_any none) (front3722_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7214 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨43745,37506,36134,40000⟩ (four ⟨46,30,40,25⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8726133236922571389118254375 ⟨3,2,3,2⟩ none none none :=
  strict_of early7214 (by decide +kernel)
theorem dead7214 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨3,2,3,2⟩ none none none :=
  certified good3722 later3722 strict7214

end NDCSGeneral.Q3.Eleven
