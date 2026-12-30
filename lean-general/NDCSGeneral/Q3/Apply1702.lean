import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1702

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1702 : good (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1702 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 20825272741556167539497528125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1702_0) (ticket_bound (by decide) verify1702_1) (ticket_bound (by decide) verify1702_2) (ticket_bound (by decide) verify1702_3) (ticket_bound (by decide) verify1702_4) (ticket_bound (by decide) verify1702_5) (ticket_bound (by decide) verify1702_6) (ticket_bound (by decide) verify1702_7) (ticket_bound (by decide) verify1702_8) (ticket_bound (by decide) verify1702_9) (ticket_bound (by decide) verify1702_10) (ticket_bound (by decide) verify1702_11) (ticket_bound (by decide) verify1702_12) (ticket_bound (by decide) verify1702_13) (ticket_bound (by decide) verify1702_14) (ticket_bound (by decide) verify1702_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1702_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 322411702080000 := by apply early_test; decide +kernel

theorem front1702_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 206174731035000 := by apply early_test; decide +kernel

theorem front1702_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 49785810360000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 49785810360000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 164451226095000 := by apply early_test; decide +kernel

theorem front1702_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 41084989785000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 41084989785000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 32269498345000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 32269498345000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 5151724625000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 5151724625000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 139499603687500 := by apply early_test; decide +kernel

theorem front1702_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 32610848497500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 32610848497500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 25945161532500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 25945161532500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 4014501482500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 4014501482500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 24046955747500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 24046955747500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3711458857500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3711458857500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 3166692112500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 3166692112500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 386579042500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 386579042500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1702_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 309855489840000 := by apply early_test; decide +kernel

theorem front1702_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 319840667640000 := by apply early_test; decide +kernel

theorem front1702_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 309858009240000 := by apply early_test; decide +kernel

theorem early1702 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 1054711483285000 := by
  have t := stage_sum front1702_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1702_1_0_any (front1702_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1702_2_0_any (front1702_2_1_any none) (front1702_2_2_any none) (front1702_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1702_3_0_any (front1702_3_1_any none) (front1702_3_2_any none) (front1702_3_3_any none) (front1702_3_4_any none) (front1702_3_5_any none) (front1702_3_6_any none) (front1702_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1702 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20825272741556167539497528125 ⟨4,4,1,1⟩ none none none :=
  strict_of early1702 (by decide +kernel)
theorem dead1702 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨4,4,1,1⟩ none none none :=
  certified good1702 later1702 strict1702

theorem early4776 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 1042155271045000 := by
  have t := stage_sum front1702_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1702_1_0_any (front1702_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1702_2_0_any (front1702_2_1_any none) (front1702_2_2_any none) (front1702_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1702_3_0_any (front1702_3_1_any none) (front1702_3_2_any none) (front1702_3_3_any none) (front1702_3_4_any none) (front1702_3_5_any none) (front1702_3_6_any none) (front1702_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4776 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20825272741556167539497528125 ⟨3,4,1,2⟩ none none none :=
  strict_of early4776 (by decide +kernel)
theorem dead4776 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨3,4,1,2⟩ none none none :=
  certified good1702 later1702 strict4776

theorem early5961 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 1052140448845000 := by
  have t := stage_sum front1702_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1702_1_0_any (front1702_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1702_2_0_any (front1702_2_1_any none) (front1702_2_2_any none) (front1702_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1702_3_0_any (front1702_3_1_any none) (front1702_3_2_any none) (front1702_3_3_any none) (front1702_3_4_any none) (front1702_3_5_any none) (front1702_3_6_any none) (front1702_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5961 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20825272741556167539497528125 ⟨3,4,2,1⟩ none none none :=
  strict_of early5961 (by decide +kernel)
theorem dead5961 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨3,4,2,1⟩ none none none :=
  certified good1702 later1702 strict5961

theorem early9741 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 1042157790445000 := by
  have t := stage_sum front1702_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1702_1_0_any (front1702_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1702_2_0_any (front1702_2_1_any none) (front1702_2_2_any none) (front1702_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ (weightAt ⟨97042,97152,74655,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1702_3_0_any (front1702_3_1_any none) (front1702_3_2_any none) (front1702_3_3_any none) (front1702_3_4_any none) (front1702_3_5_any none) (front1702_3_6_any none) (front1702_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9741 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨97042,97152,74655,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20825272741556167539497528125 ⟨2,4,2,2⟩ none none none :=
  strict_of early9741 (by decide +kernel)
theorem dead9741 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,1,3,3⟩ ⟨2,4,2,2⟩ none none none :=
  certified good1702 later1702 strict9741

end NDCSGeneral.Q3.Eleven
