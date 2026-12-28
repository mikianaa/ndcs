import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5292

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5292 : good (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5292 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 8380135949029564327970517899375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5292_0) (ticket_bound (by decide) verify5292_1) (ticket_bound (by decide) verify5292_2) (ticket_bound (by decide) verify5292_3) (ticket_bound (by decide) verify5292_4) (ticket_bound (by decide) verify5292_5) (ticket_bound (by decide) verify5292_6) (ticket_bound (by decide) verify5292_7) (ticket_bound (by decide) verify5292_8) (ticket_bound (by decide) verify5292_9) (ticket_bound (by decide) verify5292_10) (ticket_bound (by decide) verify5292_11) (ticket_bound (by decide) verify5292_12) (ticket_bound (by decide) verify5292_13) (ticket_bound (by decide) verify5292_14) (ticket_bound (by decide) verify5292_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5292_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 116887838463240000 := by apply early_test; decide +kernel

theorem front5292_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 83890183471770000 := by apply early_test; decide +kernel

theorem front5292_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 20800123121570000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 20800123121570000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 66918856965640000 := by apply early_test; decide +kernel

theorem front5292_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 16362854362365000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 16362854362365000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 12887728554730000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 12887728554730000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2246153893285000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2246153893285000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 56298401734440000 := by apply early_test; decide +kernel

theorem front5292_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 13167652342995000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 13167652342995000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 10366159875555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 10366159875555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1749528904460000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1749528904460000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 9608067302010000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 9608067302010000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1617402204855000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1617402204855000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1269048993015000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1269048993015000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 164008509200000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 164008509200000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5292_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 116835667364520000 := by apply early_test; decide +kernel

theorem front5292_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 114632445195840000 := by apply early_test; decide +kernel

theorem front5292_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 112726749554640000 := by apply early_test; decide +kernel

theorem early5292 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 414234008699130000 := by
  have t := stage_sum front5292_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5292_1_0_any (front5292_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5292_2_0_any (front5292_2_1_any none) (front5292_2_2_any none) (front5292_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5292_3_0_any (front5292_3_1_any none) (front5292_3_2_any none) (front5292_3_3_any none) (front5292_3_4_any none) (front5292_3_5_any none) (front5292_3_6_any none) (front5292_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5292 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8380135949029564327970517899375 ⟨1,2,4,3⟩ none none none :=
  strict_of early5292 (by decide +kernel)
theorem dead5292 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨1,2,4,3⟩ none none none :=
  certified good5292 later5292 strict5292

theorem early5341 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 414181837600410000 := by
  have t := stage_sum front5292_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5292_1_0_any (front5292_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5292_2_0_any (front5292_2_1_any none) (front5292_2_2_any none) (front5292_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5292_3_0_any (front5292_3_1_any none) (front5292_3_2_any none) (front5292_3_3_any none) (front5292_3_4_any none) (front5292_3_5_any none) (front5292_3_6_any none) (front5292_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5341 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8380135949029564327970517899375 ⟨1,3,3,3⟩ none none none :=
  strict_of early5341 (by decide +kernel)
theorem dead5341 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨1,3,3,3⟩ none none none :=
  certified good5292 later5292 strict5341

theorem early7516 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 411978615431730000 := by
  have t := stage_sum front5292_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5292_1_0_any (front5292_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5292_2_0_any (front5292_2_1_any none) (front5292_2_2_any none) (front5292_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5292_3_0_any (front5292_3_1_any none) (front5292_3_2_any none) (front5292_3_3_any none) (front5292_3_4_any none) (front5292_3_5_any none) (front5292_3_6_any none) (front5292_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7516 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8380135949029564327970517899375 ⟨2,1,4,3⟩ none none none :=
  strict_of early7516 (by decide +kernel)
theorem dead7516 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨2,1,4,3⟩ none none none :=
  certified good5292 later5292 strict7516

theorem early9249 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 410072919790530000 := by
  have t := stage_sum front5292_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5292_1_0_any (front5292_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5292_2_0_any (front5292_2_1_any none) (front5292_2_2_any none) (front5292_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨39123495,37148220,34727746,40158000⟩ (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5292_3_0_any (front5292_3_1_any none) (front5292_3_2_any none) (front5292_3_3_any none) (front5292_3_4_any none) (front5292_3_5_any none) (front5292_3_6_any none) (front5292_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9249 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨39123495,37148220,34727746,40158000⟩ (four ⟨38,33,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8380135949029564327970517899375 ⟨2,2,4,2⟩ none none none :=
  strict_of early9249 (by decide +kernel)
theorem dead9249 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨2,2,4,2⟩ none none none :=
  certified good5292 later5292 strict9249

end NDCSGeneral.Q3.Eleven
