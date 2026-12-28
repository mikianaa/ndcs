import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes5784

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5784 : good (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5784 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 3598750143038741503540129643125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify5784_0) (Factor.receipt_bound (by decide) verify5784_1) (Factor.receipt_bound (by decide) verify5784_2) (Factor.receipt_bound (by decide) verify5784_3) (Factor.receipt_bound (by decide) verify5784_4) (Factor.receipt_bound (by decide) verify5784_5) (Factor.receipt_bound (by decide) verify5784_6) (Factor.receipt_bound (by decide) verify5784_7) (Factor.receipt_bound (by decide) verify5784_8) (Factor.receipt_bound (by decide) verify5784_9) (Factor.receipt_bound (by decide) verify5784_10) (Factor.receipt_bound (by decide) verify5784_11) (Factor.receipt_bound (by decide) verify5784_12) (Factor.receipt_bound (by decide) verify5784_13) (Factor.receipt_bound (by decide) verify5784_14) (Factor.receipt_bound (by decide) verify5784_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5784_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 50382334585440000 := by apply early_test; decide +kernel

theorem front5784_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 35994101312910000 := by apply early_test; decide +kernel

theorem front5784_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 8769034254630000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 8769034254630000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 28713235906280000 := by apply early_test; decide +kernel

theorem front5784_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 6931203040130000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 6931203040130000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 5600322091845000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 5600322091845000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 948619253265000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 948619253265000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 24156223357475000 := by apply early_test; decide +kernel

theorem front5784_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 5547806441280000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 5547806441280000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 4500140573700000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 4500140573700000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 739006466565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 739006466565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 4170709862415000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 4170709862415000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 683205334020000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 683205334020000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 546972038280000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 546972038280000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 69392876025000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 69392876025000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5784_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 49343040952920000 := by apply early_test; decide +kernel

theorem front5784_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 48697474007520000 := by apply early_test; decide +kernel

theorem early5784 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 177752307394260000 := by
  have t := stage_sum front5784_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5784_1_0_any (front5784_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5784_2_0_any (front5784_2_1_any none) (front5784_2_2_any none) (front5784_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5784_3_0_any (front5784_3_1_any none) (front5784_3_2_any none) (front5784_3_3_any none) (front5784_3_4_any none) (front5784_3_5_any none) (front5784_3_6_any none) (front5784_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5784 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 3598750143038741503540129643125 ⟨1,2,3,4⟩ none none none :=
  strict_of early5784 (by decide +kernel)
theorem dead5784 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨1,2,3,4⟩ none none none :=
  certified good5784 later5784 strict5784

theorem early8124 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 176713013761740000 := by
  have t := stage_sum front5784_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5784_1_0_any (front5784_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5784_2_0_any (front5784_2_1_any none) (front5784_2_2_any none) (front5784_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5784_3_0_any (front5784_3_1_any none) (front5784_3_2_any none) (front5784_3_3_any none) (front5784_3_4_any none) (front5784_3_5_any none) (front5784_3_6_any none) (front5784_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8124 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 3598750143038741503540129643125 ⟨2,1,3,4⟩ none none none :=
  strict_of early8124 (by decide +kernel)
theorem dead8124 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2,1,3,4⟩ none none none :=
  certified good5784 later5784 strict8124

theorem early9509 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 176067446816340000 := by
  have t := stage_sum front5784_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5784_1_0_any (front5784_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5784_2_0_any (front5784_2_1_any none) (front5784_2_2_any none) (front5784_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨16678800,16099425,14016384,18400000⟩ (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5784_3_0_any (front5784_3_1_any none) (front5784_3_2_any none) (front5784_3_3_any none) (front5784_3_4_any none) (front5784_3_5_any none) (front5784_3_6_any none) (front5784_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9509 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨16678800,16099425,14016384,18400000⟩ (four ⟨38,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 3598750143038741503540129643125 ⟨2,2,2,4⟩ none none none :=
  strict_of early9509 (by decide +kernel)
theorem dead9509 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2,2,2,4⟩ none none none :=
  certified good5784 later5784 strict9509

end NDCSGeneral.Q3.Eleven
