import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7767

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7767 : good (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7767 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 11497120350619024345033979241250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7767_0) (ticket_bound (by decide) verify7767_1) (ticket_bound (by decide) verify7767_2) (ticket_bound (by decide) verify7767_3) (ticket_bound (by decide) verify7767_4) (ticket_bound (by decide) verify7767_5) (ticket_bound (by decide) verify7767_6) (ticket_bound (by decide) verify7767_7) (ticket_bound (by decide) verify7767_8) (ticket_bound (by decide) verify7767_9) (ticket_bound (by decide) verify7767_10) (ticket_bound (by decide) verify7767_11) (ticket_bound (by decide) verify7767_12) (ticket_bound (by decide) verify7767_13) (ticket_bound (by decide) verify7767_14) (ticket_bound (by decide) verify7767_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7767_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 159885937565640000 := by apply early_test; decide +kernel

theorem front7767_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 115245704227485000 := by apply early_test; decide +kernel

theorem front7767_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 28008348761380000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 28008348761380000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 91555667682155000 := by apply early_test; decide +kernel

theorem front7767_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 22039068336755000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 22039068336755000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 17865274738170000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 17865274738170000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 3039554785440000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 3039554785440000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 76856972014425000 := by apply early_test; decide +kernel

theorem front7767_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 17697698294955000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 17697698294955000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 14363342070675000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 14363342070675000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 2368180842915000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 2368180842915000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 13312443556665000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 13312443556665000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 2189383502595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 2189383502595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1752559902555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1752559902555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 222612759075000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 222612759075000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7767_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 157767738490440000 := by apply early_test; decide +kernel

theorem front7767_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 155947037566320000 := by apply early_test; decide +kernel

theorem early7767 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 566402749040885000 := by
  have t := stage_sum front7767_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7767_1_0_any (front7767_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7767_2_0_any (front7767_2_1_any none) (front7767_2_2_any none) (front7767_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7767_3_0_any (front7767_3_1_any none) (front7767_3_2_any none) (front7767_3_3_any none) (front7767_3_4_any none) (front7767_3_5_any none) (front7767_3_6_any none) (front7767_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7767 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11497120350619024345033979241250 ⟨2,1,3,4⟩ none none none :=
  strict_of early7767 (by decide +kernel)
theorem dead7767 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨2,1,3,4⟩ none none none :=
  certified good7767 later7767 strict7767

theorem early9177 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 564284549965685000 := by
  have t := stage_sum front7767_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7767_1_0_any (front7767_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7767_2_0_any (front7767_2_1_any none) (front7767_2_2_any none) (front7767_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7767_3_0_any (front7767_3_1_any none) (front7767_3_2_any none) (front7767_3_3_any none) (front7767_3_4_any none) (front7767_3_5_any none) (front7767_3_6_any none) (front7767_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9177 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11497120350619024345033979241250 ⟨1,2,3,4⟩ none none none :=
  strict_of early9177 (by decide +kernel)
theorem dead9177 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨1,2,3,4⟩ none none none :=
  certified good7767 later7767 strict9177

theorem early10423 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 562463849041565000 := by
  have t := stage_sum front7767_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7767_1_0_any (front7767_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7767_2_0_any (front7767_2_1_any none) (front7767_2_2_any none) (front7767_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨52245540,53209500,44417079,58900000⟩ (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7767_3_0_any (front7767_3_1_any none) (front7767_3_2_any none) (front7767_3_3_any none) (front7767_3_4_any none) (front7767_3_5_any none) (front7767_3_6_any none) (front7767_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10423 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨52245540,53209500,44417079,58900000⟩ (four ⟨35,37,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11497120350619024345033979241250 ⟨2,2,2,4⟩ none none none :=
  strict_of early10423 (by decide +kernel)
theorem dead10423 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨2,2,2,4⟩ none none none :=
  certified good7767 later7767 strict10423

end NDCSGeneral.Q3.Eleven
