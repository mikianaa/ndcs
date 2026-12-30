import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes5112

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5112 : good (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5112 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 1773726580545080179355584625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify5112_0) (Factor.receipt_bound (by decide) verify5112_1) (Factor.receipt_bound (by decide) verify5112_2) (Factor.receipt_bound (by decide) verify5112_3) (Factor.receipt_bound (by decide) verify5112_4) (Factor.receipt_bound (by decide) verify5112_5) (Factor.receipt_bound (by decide) verify5112_6) (Factor.receipt_bound (by decide) verify5112_7) (Factor.receipt_bound (by decide) verify5112_8) (Factor.receipt_bound (by decide) verify5112_9) (Factor.receipt_bound (by decide) verify5112_10) (Factor.receipt_bound (by decide) verify5112_11) (Factor.receipt_bound (by decide) verify5112_12) (Factor.receipt_bound (by decide) verify5112_13) (Factor.receipt_bound (by decide) verify5112_14) (Factor.receipt_bound (by decide) verify5112_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5112_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 23777126568000 := by apply early_test; decide +kernel

theorem front5112_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 16956303897000 := by apply early_test; decide +kernel

theorem front5112_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 4521776025000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 4521776025000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 13399046281000 := by apply early_test; decide +kernel

theorem front5112_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 3605776925000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 3605776925000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 2847901523000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 2847901523000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 492988355000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 492988355000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 11553347704500 := by apply early_test; decide +kernel

theorem front5112_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 2898037922500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 2898037922500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 2287721279500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 2287721279500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 384145977500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 384145977500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 2120197660500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 2120197660500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 355146662500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 355146662500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 281422403500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 281422403500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 36154197500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 36154197500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5112_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 23742968808000 := by apply early_test; decide +kernel

theorem front5112_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 21600683208000 := by apply early_test; decide +kernel

theorem early5112 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 85517093382000 := by
  have t := stage_sum front5112_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5112_1_0_any (front5112_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5112_2_0_any (front5112_2_1_any none) (front5112_2_2_any none) (front5112_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5112_3_0_any (front5112_3_1_any none) (front5112_3_2_any none) (front5112_3_3_any none) (front5112_3_4_any none) (front5112_3_5_any none) (front5112_3_6_any none) (front5112_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5112 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1773726580545080179355584625 ⟨1,2,3,4⟩ none none none :=
  strict_of early5112 (by decide +kernel)
theorem dead5112 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,2,3,4⟩ none none none :=
  certified good5112 later5112 strict5112

theorem early5245 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 85482935622000 := by
  have t := stage_sum front5112_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5112_1_0_any (front5112_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5112_2_0_any (front5112_2_1_any none) (front5112_2_2_any none) (front5112_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5112_3_0_any (front5112_3_1_any none) (front5112_3_2_any none) (front5112_3_3_any none) (front5112_3_4_any none) (front5112_3_5_any none) (front5112_3_6_any none) (front5112_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5245 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1773726580545080179355584625 ⟨2,1,3,4⟩ none none none :=
  strict_of early5245 (by decide +kernel)
theorem dead5245 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨2,1,3,4⟩ none none none :=
  certified good5112 later5112 strict5245

theorem early14078 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 83340650022000 := by
  have t := stage_sum front5112_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5112_1_0_any (front5112_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5112_2_0_any (front5112_2_1_any none) (front5112_2_2_any none) (front5112_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨8712,10000,6052,6501⟩ (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5112_3_0_any (front5112_3_1_any none) (front5112_3_2_any none) (front5112_3_3_any none) (front5112_3_4_any none) (front5112_3_5_any none) (front5112_3_6_any none) (front5112_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict14078 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨8712,10000,6052,6501⟩ (four ⟨33,31,31,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1773726580545080179355584625 ⟨2,2,2,4⟩ none none none :=
  strict_of early14078 (by decide +kernel)
theorem dead14078 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨2,2,2,4⟩ none none none :=
  certified good5112 later5112 strict14078

end NDCSGeneral.Q3.Eleven
