import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8310

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8310 : good (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8310 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 741583800237753750237940612500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8310_0) (ticket_bound (by decide) verify8310_1) (ticket_bound (by decide) verify8310_2) (ticket_bound (by decide) verify8310_3) (ticket_bound (by decide) verify8310_4) (ticket_bound (by decide) verify8310_5) (ticket_bound (by decide) verify8310_6) (ticket_bound (by decide) verify8310_7) (ticket_bound (by decide) verify8310_8) (ticket_bound (by decide) verify8310_9) (ticket_bound (by decide) verify8310_10) (ticket_bound (by decide) verify8310_11) (ticket_bound (by decide) verify8310_12) (ticket_bound (by decide) verify8310_13) (ticket_bound (by decide) verify8310_14) (ticket_bound (by decide) verify8310_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8310_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 10415506224240000 := by apply early_test; decide +kernel

theorem front8310_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 7436528242260000 := by apply early_test; decide +kernel

theorem front8310_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1800294427230000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1800294427230000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 5916650576230000 := by apply early_test; decide +kernel

theorem front8310_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1414886346880000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1414886346880000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1154619398295000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1154619398295000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 194860451415000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 194860451415000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 4973758314175000 := by apply early_test; decide +kernel

theorem front8310_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1138740334830000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1138740334830000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 927844281450000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 927844281450000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 151808562465000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 151808562465000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 859925493315000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 859925493315000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 140346182970000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 140346182970000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 112818823830000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 112818823830000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 14260008525000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 14260008525000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8310_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 10356243730560000 := by apply early_test; decide +kernel

theorem front8310_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 10245809358720000 := by apply early_test; decide +kernel

theorem early8310 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 36652847668110000 := by
  have t := stage_sum front8310_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8310_1_0_any (front8310_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8310_2_0_any (front8310_2_1_any none) (front8310_2_2_any none) (front8310_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8310_3_0_any (front8310_3_1_any none) (front8310_3_2_any none) (front8310_3_3_any none) (front8310_3_4_any none) (front8310_3_5_any none) (front8310_3_6_any none) (front8310_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8310 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 741583800237753750237940612500 ⟨2,1,3,4⟩ none none none :=
  strict_of early8310 (by decide +kernel)
theorem dead8310 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨2,1,3,4⟩ none none none :=
  certified good8310 later8310 strict8310

theorem early8921 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 36593585174430000 := by
  have t := stage_sum front8310_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8310_1_0_any (front8310_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8310_2_0_any (front8310_2_1_any none) (front8310_2_2_any none) (front8310_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8310_3_0_any (front8310_3_1_any none) (front8310_3_2_any none) (front8310_3_3_any none) (front8310_3_4_any none) (front8310_3_5_any none) (front8310_3_6_any none) (front8310_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8921 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 741583800237753750237940612500 ⟨1,2,3,4⟩ none none none :=
  strict_of early8921 (by decide +kernel)
theorem dead8921 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨1,2,3,4⟩ none none none :=
  certified good8310 later8310 strict8921

theorem early10060 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 36483150802590000 := by
  have t := stage_sum front8310_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8310_1_0_any (front8310_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8310_2_0_any (front8310_2_1_any none) (front8310_2_2_any none) (front8310_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨3330225,3363840,2882034,3800000⟩ (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8310_3_0_any (front8310_3_1_any none) (front8310_3_2_any none) (front8310_3_3_any none) (front8310_3_4_any none) (front8310_3_5_any none) (front8310_3_6_any none) (front8310_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10060 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3330225,3363840,2882034,3800000⟩ (four ⟨34,35,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 741583800237753750237940612500 ⟨2,2,2,4⟩ none none none :=
  strict_of early10060 (by decide +kernel)
theorem dead10060 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨2,2,2,4⟩ none none none :=
  certified good8310 later8310 strict10060

end NDCSGeneral.Q3.Eleven
