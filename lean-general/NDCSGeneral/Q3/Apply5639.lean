import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes5639

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5639 : good (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5639 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 40954456848937016405189918125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify5639_0) (Factor.receipt_bound (by decide) verify5639_1) (Factor.receipt_bound (by decide) verify5639_2) (Factor.receipt_bound (by decide) verify5639_3) (Factor.receipt_bound (by decide) verify5639_4) (Factor.receipt_bound (by decide) verify5639_5) (Factor.receipt_bound (by decide) verify5639_6) (Factor.receipt_bound (by decide) verify5639_7) (Factor.receipt_bound (by decide) verify5639_8) (Factor.receipt_bound (by decide) verify5639_9) (Factor.receipt_bound (by decide) verify5639_10) (Factor.receipt_bound (by decide) verify5639_11) (Factor.receipt_bound (by decide) verify5639_12) (Factor.receipt_bound (by decide) verify5639_13) (Factor.receipt_bound (by decide) verify5639_14) (Factor.receipt_bound (by decide) verify5639_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5639_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 634620682800000 := by apply early_test; decide +kernel

theorem front5639_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 405345291390000 := by apply early_test; decide +kernel

theorem front5639_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 96307386630000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 96307386630000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 322634587805000 := by apply early_test; decide +kernel

theorem front5639_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 79613881245000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 79613881245000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 63533937140000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 63533937140000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 10394658670000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 10394658670000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 273810133375000 := by apply early_test; decide +kernel

theorem front5639_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 63161822130000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 63161822130000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 51119853035000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 51119853035000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 8097899395000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 8097899395000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 47382562615000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 47382562615000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 7486448885000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 7486448885000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 6272367995000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 6272367995000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 761065715000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 761065715000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5639_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 404801558460000 := by apply early_test; decide +kernel

theorem front5639_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 405889024320000 := by apply early_test; decide +kernel

theorem front5639_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 605647635840000 := by apply early_test; decide +kernel

theorem front5639_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 405889024320000 := by apply early_test; decide +kernel

theorem front5639_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 603873978240000 := by apply early_test; decide +kernel

theorem front5639_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 631320746160000 := by apply early_test; decide +kernel

theorem front5639_1_0_3511 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 404233971895000 := by apply early_test; decide +kernel

theorem front5639_1_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 388133069935000 := by apply early_test; decide +kernel

theorem front5639_1_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 372032167975000 := by apply early_test; decide +kernel

theorem early2756 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none ≤ 2070542578825000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front5639_1_0_1144 (front5639_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2756 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early2756 (by decide +kernel)
theorem dead2756 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good5639 later5639 strict2756

theorem early3652 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none ≤ 2069998845895000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front5639_1_0_1153 (front5639_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3652 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early3652 (by decide +kernel)
theorem dead3652 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good5639 later5639 strict3652

theorem early4157 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none ≤ 2071086311755000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front5639_1_0_1135 (front5639_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4157 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early4157 (by decide +kernel)
theorem dead4157 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good5639 later5639 strict4157

theorem early5639 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 2042113264795000 := by
  have t := stage_sum front5639_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5639_1_0_any (front5639_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5639 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨2,4,2,2⟩ none none none :=
  strict_of early5639 (by decide +kernel)
theorem dead5639 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨2,4,2,2⟩ none none none :=
  certified good5639 later5639 strict5639

theorem early5970 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 2040339607195000 := by
  have t := stage_sum front5639_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5639_1_0_any (front5639_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5970 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,2,1⟩ none none none :=
  strict_of early5970 (by decide +kernel)
theorem dead5970 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,2,1⟩ none none none :=
  certified good5639 later5639 strict5970

theorem early6813 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨1,1,4,4⟩) none none ≤ 2067242642185000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front5639_1_0_1144 (front5639_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6813 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early6813 (by decide +kernel)
theorem dead6813 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good5639 later5639 strict6813

theorem early7795 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨1,1,5,3⟩) none none ≤ 2066698909255000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front5639_1_0_1153 (front5639_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7795 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early7795 (by decide +kernel)
theorem dead7795 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good5639 later5639 strict7795

theorem early8862 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨1,1,3,5⟩) none none ≤ 2067786375115000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front5639_1_0_1135 (front5639_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8862 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early8862 (by decide +kernel)
theorem dead8862 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good5639 later5639 strict8862

theorem early12644 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨3,5,1,1⟩) none none ≤ 2066131322690000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front5639_1_0_3511 (front5639_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12644 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early12644 (by decide +kernel)
theorem dead12644 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good5639 later5639 strict12644

theorem early12752 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none ≤ 2069431259330000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front5639_1_0_3511 (front5639_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12752 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early12752 (by decide +kernel)
theorem dead12752 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good5639 later5639 strict12752

theorem early15326 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨4,4,1,1⟩) none none ≤ 2050030420730000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front5639_1_0_4411 (front5639_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict15326 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early15326 (by decide +kernel)
theorem dead15326 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good5639 later5639 strict15326

theorem early15398 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none ≤ 2053330357370000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front5639_1_0_4411 (front5639_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict15398 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early15398 (by decide +kernel)
theorem dead15398 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good5639 later5639 strict15398

theorem early16231 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ (some ⟨5,3,1,1⟩) none none ≤ 2033929518770000 := by
  have t := stage_sum front5639_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front5639_1_0_5311 (front5639_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16231 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨3,4,1,2⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early16231 (by decide +kernel)
theorem dead16231 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,4,1,2⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good5639 later5639 strict16231

theorem early16256 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none ≤ 2037229455410000 := by
  have t := stage_sum front5639_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front5639_1_0_5311 (front5639_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5639_2_0_any (front5639_2_1_any none) (front5639_2_2_any none) (front5639_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨191312,191422,157509,180000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5639_3_0_any (front5639_3_1_any none) (front5639_3_2_any none) (front5639_3_3_any none) (front5639_3_4_any none) (front5639_3_5_any none) (front5639_3_6_any none) (front5639_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16256 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨191312,191422,157509,180000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 40954456848937016405189918125 ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early16256 (by decide +kernel)
theorem dead16256 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good5639 later5639 strict16256

end NDCSGeneral.Q3.Eleven
