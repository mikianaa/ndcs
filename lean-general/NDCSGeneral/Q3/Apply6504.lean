import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes6504

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good6504 : good (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later6504 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 569610773143415922908796675625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify6504_0) (Factor.receipt_bound (by decide) verify6504_1) (Factor.receipt_bound (by decide) verify6504_2) (Factor.receipt_bound (by decide) verify6504_3) (Factor.receipt_bound (by decide) verify6504_4) (Factor.receipt_bound (by decide) verify6504_5) (Factor.receipt_bound (by decide) verify6504_6) (Factor.receipt_bound (by decide) verify6504_7) (Factor.receipt_bound (by decide) verify6504_8) (Factor.receipt_bound (by decide) verify6504_9) (Factor.receipt_bound (by decide) verify6504_10) (Factor.receipt_bound (by decide) verify6504_11) (Factor.receipt_bound (by decide) verify6504_12) (Factor.receipt_bound (by decide) verify6504_13) (Factor.receipt_bound (by decide) verify6504_14) (Factor.receipt_bound (by decide) verify6504_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front6504_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 7925315193120000 := by apply early_test; decide +kernel

theorem front6504_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 5705329629675000 := by apply early_test; decide +kernel

theorem front6504_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1408105931050000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1408105931050000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 4548247332155000 := by apply early_test; decide +kernel

theorem front6504_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1109015727165000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1109015727165000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 877212408045000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 877212408045000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 151777773185000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 151777773185000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3826961262307500 := by apply early_test; decide +kernel

theorem front6504_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 892127080642500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 892127080642500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 705242110582500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 705242110582500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 118220554007500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 118220554007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 653641380697500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 653641380697500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 109292449702500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 109292449702500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 86033351962500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 86033351962500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11083302347500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11083302347500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6504_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 7875695291880000 := by apply early_test; decide +kernel

theorem front6504_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 7744333802400000 := by apply early_test; decide +kernel

theorem early6504 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 28127605486645000 := by
  have t := stage_sum front6504_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6504_1_0_any (front6504_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6504_2_0_any (front6504_2_1_any none) (front6504_2_2_any none) (front6504_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6504_3_0_any (front6504_3_1_any none) (front6504_3_2_any none) (front6504_3_3_any none) (front6504_3_4_any none) (front6504_3_5_any none) (front6504_3_6_any none) (front6504_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6504 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 569610773143415922908796675625 ⟨2,1,4,3⟩ none none none :=
  strict_of early6504 (by decide +kernel)
theorem dead6504 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2,1,4,3⟩ none none none :=
  certified good6504 later6504 strict6504

theorem early7223 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 28077985585405000 := by
  have t := stage_sum front6504_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6504_1_0_any (front6504_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6504_2_0_any (front6504_2_1_any none) (front6504_2_2_any none) (front6504_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6504_3_0_any (front6504_3_1_any none) (front6504_3_2_any none) (front6504_3_3_any none) (front6504_3_4_any none) (front6504_3_5_any none) (front6504_3_6_any none) (front6504_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7223 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 569610773143415922908796675625 ⟨1,2,4,3⟩ none none none :=
  strict_of early7223 (by decide +kernel)
theorem dead7223 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨1,2,4,3⟩ none none none :=
  certified good6504 later6504 strict7223

theorem early9029 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 27946624095925000 := by
  have t := stage_sum front6504_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6504_1_0_any (front6504_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6504_2_0_any (front6504_2_1_any none) (front6504_2_2_any none) (front6504_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨2549895,2575584,2369072,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6504_3_0_any (front6504_3_1_any none) (front6504_3_2_any none) (front6504_3_3_any none) (front6504_3_4_any none) (front6504_3_5_any none) (front6504_3_6_any none) (front6504_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9029 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2549895,2575584,2369072,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 569610773143415922908796675625 ⟨2,2,4,2⟩ none none none :=
  strict_of early9029 (by decide +kernel)
theorem dead9029 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2,2,4,2⟩ none none none :=
  certified good6504 later6504 strict9029

end NDCSGeneral.Q3.Eleven
