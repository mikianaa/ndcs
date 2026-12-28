import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes3954

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good3954 : good (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later3954 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 967722587747183094723454482500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify3954_0) (Factor.receipt_bound (by decide) verify3954_1) (Factor.receipt_bound (by decide) verify3954_2) (Factor.receipt_bound (by decide) verify3954_3) (Factor.receipt_bound (by decide) verify3954_4) (Factor.receipt_bound (by decide) verify3954_5) (Factor.receipt_bound (by decide) verify3954_6) (Factor.receipt_bound (by decide) verify3954_7) (Factor.receipt_bound (by decide) verify3954_8) (Factor.receipt_bound (by decide) verify3954_9) (Factor.receipt_bound (by decide) verify3954_10) (Factor.receipt_bound (by decide) verify3954_11) (Factor.receipt_bound (by decide) verify3954_12) (Factor.receipt_bound (by decide) verify3954_13) (Factor.receipt_bound (by decide) verify3954_14) (Factor.receipt_bound (by decide) verify3954_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front3954_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 13636222930200000 := by apply early_test; decide +kernel

theorem front3954_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 9669952470945000 := by apply early_test; decide +kernel

theorem front3954_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 2370632912960000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 2370632912960000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 7707594673235000 := by apply early_test; decide +kernel

theorem front3954_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1858143624720000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1858143624720000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1504907497140000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1504907497140000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 257527209630000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 257527209630000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 6476012513050000 := by apply early_test; decide +kernel

theorem front3954_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1497109655760000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1497109655760000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 1210306988400000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 1210306988400000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 200627521230000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 200627521230000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 1121783017980000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 1121783017980000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 185478861840000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 185478861840000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 148019343360000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 148019343360000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 18843608550000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 18843608550000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3954_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 13187585469240000 := by apply early_test; decide +kernel

theorem front3954_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 13001513325840000 := by apply early_test; decide +kernel

theorem early3954 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 47863162829000000 := by
  have t := stage_sum front3954_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3954_1_0_any (front3954_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3954_2_0_any (front3954_2_1_any none) (front3954_2_2_any none) (front3954_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3954_3_0_any (front3954_3_1_any none) (front3954_3_2_any none) (front3954_3_3_any none) (front3954_3_4_any none) (front3954_3_5_any none) (front3954_3_6_any none) (front3954_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3954 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 967722587747183094723454482500 ⟨1,2,3,4⟩ none none none :=
  strict_of early3954 (by decide +kernel)
theorem dead3954 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨1,2,3,4⟩ none none none :=
  certified good3954 later3954 strict3954

theorem early7605 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 47414525368040000 := by
  have t := stage_sum front3954_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3954_1_0_any (front3954_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3954_2_0_any (front3954_2_1_any none) (front3954_2_2_any none) (front3954_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3954_3_0_any (front3954_3_1_any none) (front3954_3_2_any none) (front3954_3_3_any none) (front3954_3_4_any none) (front3954_3_5_any none) (front3954_3_6_any none) (front3954_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7605 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 967722587747183094723454482500 ⟨2,1,3,4⟩ none none none :=
  strict_of early7605 (by decide +kernel)
theorem dead7605 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨2,1,3,4⟩ none none none :=
  certified good3954 later3954 strict7605

theorem early9092 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 47228453224640000 := by
  have t := stage_sum front3954_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3954_1_0_any (front3954_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3954_2_0_any (front3954_2_1_any none) (front3954_2_2_any none) (front3954_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4630500,4257450,3763053,4900000⟩ (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3954_3_0_any (front3954_3_1_any none) (front3954_3_2_any none) (front3954_3_3_any none) (front3954_3_4_any none) (front3954_3_5_any none) (front3954_3_6_any none) (front3954_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9092 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4630500,4257450,3763053,4900000⟩ (four ⟨41,32,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 967722587747183094723454482500 ⟨2,2,2,4⟩ none none none :=
  strict_of early9092 (by decide +kernel)
theorem dead9092 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨2,2,2,4⟩ none none none :=
  certified good3954 later3954 strict9092

end NDCSGeneral.Q3.Eleven
