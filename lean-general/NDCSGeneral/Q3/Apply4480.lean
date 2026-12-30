import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes4480

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good4480 : good (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later4480 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 4060358141112955834459604375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify4480_0) (Factor.receipt_bound (by decide) verify4480_1) (Factor.receipt_bound (by decide) verify4480_2) (Factor.receipt_bound (by decide) verify4480_3) (Factor.receipt_bound (by decide) verify4480_4) (Factor.receipt_bound (by decide) verify4480_5) (Factor.receipt_bound (by decide) verify4480_6) (Factor.receipt_bound (by decide) verify4480_7) (Factor.receipt_bound (by decide) verify4480_8) (Factor.receipt_bound (by decide) verify4480_9) (Factor.receipt_bound (by decide) verify4480_10) (Factor.receipt_bound (by decide) verify4480_11) (Factor.receipt_bound (by decide) verify4480_12) (Factor.receipt_bound (by decide) verify4480_13) (Factor.receipt_bound (by decide) verify4480_14) (Factor.receipt_bound (by decide) verify4480_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front4480_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 65120257800000 := by apply early_test; decide +kernel

theorem front4480_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 40407774810000 := by apply early_test; decide +kernel

theorem front4480_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 9593512760000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 9593512760000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 32016452410000 := by apply early_test; decide +kernel

theorem front4480_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 7895020065000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 7895020065000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 6305179130000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 6305179130000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 980033510000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 980033510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 27266658382500 := by apply early_test; decide +kernel

theorem front4480_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 6271713667500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 6271713667500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 5068788512500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 5068788512500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 763638942500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 763638942500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 4697895622500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 4697895622500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 705989912500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 705989912500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 618073832500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 618073832500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 73206282500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 73206282500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4480_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 64832621880000 := by apply early_test; decide +kernel

theorem front4480_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 64586542800000 := by apply early_test; decide +kernel

theorem early4480 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 207784195640000 := by
  have t := stage_sum front4480_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4480_1_0_any (front4480_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4480_2_0_any (front4480_2_1_any none) (front4480_2_2_any none) (front4480_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4480_3_0_any (front4480_3_1_any none) (front4480_3_2_any none) (front4480_3_3_any none) (front4480_3_4_any none) (front4480_3_5_any none) (front4480_3_6_any none) (front4480_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4480 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4060358141112955834459604375 ⟨4,4,1,1⟩ none none none :=
  strict_of early4480 (by decide +kernel)
theorem dead4480 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨4,4,1,1⟩ none none none :=
  certified good4480 later4480 strict4480

theorem early4995 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 207496559720000 := by
  have t := stage_sum front4480_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4480_1_0_any (front4480_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4480_2_0_any (front4480_2_1_any none) (front4480_2_2_any none) (front4480_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4480_3_0_any (front4480_3_1_any none) (front4480_3_2_any none) (front4480_3_3_any none) (front4480_3_4_any none) (front4480_3_5_any none) (front4480_3_6_any none) (front4480_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4995 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4060358141112955834459604375 ⟨3,4,1,2⟩ none none none :=
  strict_of early4995 (by decide +kernel)
theorem dead4995 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨3,4,1,2⟩ none none none :=
  certified good4480 later4480 strict4995

theorem early5461 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 207250480640000 := by
  have t := stage_sum front4480_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4480_1_0_any (front4480_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4480_2_0_any (front4480_2_1_any none) (front4480_2_2_any none) (front4480_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨18986,18975,14517,18000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4480_3_0_any (front4480_3_1_any none) (front4480_3_2_any none) (front4480_3_3_any none) (front4480_3_4_any none) (front4480_3_5_any none) (front4480_3_6_any none) (front4480_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5461 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨18986,18975,14517,18000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4060358141112955834459604375 ⟨3,4,2,1⟩ none none none :=
  strict_of early5461 (by decide +kernel)
theorem dead5461 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨3,4,2,1⟩ none none none :=
  certified good4480 later4480 strict5461

end NDCSGeneral.Q3.Eleven
