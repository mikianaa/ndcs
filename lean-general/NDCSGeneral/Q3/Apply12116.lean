import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes12116

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good12116 : good (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later12116 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1039280,1026861,699741,870000⟩ (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 200498699876612888737142923750 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1039280,1026861,699741,870000⟩ (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify12116_0) (ticket_bound (by decide) verify12116_1) (ticket_bound (by decide) verify12116_2) (ticket_bound (by decide) verify12116_3) (ticket_bound (by decide) verify12116_4) (ticket_bound (by decide) verify12116_5) (ticket_bound (by decide) verify12116_6) (ticket_bound (by decide) verify12116_7) (ticket_bound (by decide) verify12116_8) (ticket_bound (by decide) verify12116_9) (ticket_bound (by decide) verify12116_10) (ticket_bound (by decide) verify12116_11) (ticket_bound (by decide) verify12116_12) (ticket_bound (by decide) verify12116_13) (ticket_bound (by decide) verify12116_14) (ticket_bound (by decide) verify12116_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front12116_0_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,5,1,1⟩) [] [] ≤ 3025200313200000 := by apply early_test; decide +kernel

theorem front12116_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 1967942403960000 := by apply early_test; decide +kernel

theorem front12116_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 465532993835000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 465532993835000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1556965942725000 := by apply early_test; decide +kernel

theorem front12116_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 372429191415000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 372429191415000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 315366792175000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 315366792175000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 50441344555000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 50441344555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1329571463067500 := by apply early_test; decide +kernel

theorem front12116_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 296379807427500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 296379807427500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 253827293732500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 253827293732500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 39306094222500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 39306094222500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 235276305957500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 235276305957500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 36338956307500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 36338956307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 31215440432500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 31215440432500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12116_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3700439242500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3700439242500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early12116 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1039280,1026861,699741,870000⟩ (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ none none none ≤ 9979494782255000 := by
  have t := stage_sum front12116_0_0_3511 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front12116_1_0_any (front12116_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front12116_2_0_any (front12116_2_1_any none) (front12116_2_2_any none) (front12116_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨1039280,1026861,699741,870000⟩ (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front12116_3_0_any (front12116_3_1_any none) (front12116_3_2_any none) (front12116_3_3_any none) (front12116_3_4_any none) (front12116_3_5_any none) (front12116_3_6_any none) (front12116_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12116 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1039280,1026861,699741,870000⟩ (four ⟨43,50,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 200498699876612888737142923750 ⟨3,5,1,1⟩ none none none :=
  strict_of early12116 (by decide +kernel)
theorem dead12116 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3,5,1,1⟩ none none none :=
  certified good12116 later12116 strict12116

end NDCSGeneral.Q3.Eleven
