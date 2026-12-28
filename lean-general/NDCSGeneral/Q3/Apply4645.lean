import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes4645

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good4645 : good (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later4645 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 204802400371379412257663161875 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify4645_0) (ticket_bound (by decide) verify4645_1) (ticket_bound (by decide) verify4645_2) (ticket_bound (by decide) verify4645_3) (ticket_bound (by decide) verify4645_4) (ticket_bound (by decide) verify4645_5) (ticket_bound (by decide) verify4645_6) (ticket_bound (by decide) verify4645_7) (ticket_bound (by decide) verify4645_8) (ticket_bound (by decide) verify4645_9) (ticket_bound (by decide) verify4645_10) (ticket_bound (by decide) verify4645_11) (ticket_bound (by decide) verify4645_12) (ticket_bound (by decide) verify4645_13) (ticket_bound (by decide) verify4645_14) (ticket_bound (by decide) verify4645_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front4645_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 3035328142080000 := by apply early_test; decide +kernel

theorem front4645_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 2025453042795000 := by apply early_test; decide +kernel

theorem front4645_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 484659507345000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 484659507345000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1607693822195000 := by apply early_test; decide +kernel

theorem front4645_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 391581536595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 391581536595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 319670165885000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 319670165885000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 52328558755000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 52328558755000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1368871463482500 := by apply early_test; decide +kernel

theorem front4645_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 310719787537500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 310719787537500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 257215473587500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 257215473587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 40763948872500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 40763948872500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 238411346182500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 238411346182500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 37685798357500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 37685798357500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 31565944727500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 31565944727500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3826142692500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3826142692500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4645_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 3027830938080000 := by apply early_test; decide +kernel

theorem front4645_0_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,3,2⟩) [] [] ≤ 2973364772040000 := by apply early_test; decide +kernel

theorem front4645_0_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,3,2⟩) [] [] ≤ 2973364772040000 := by apply early_test; decide +kernel

theorem front4645_0_0_3331 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,3,1⟩) [] [] ≤ 2965867568040000 := by apply early_test; decide +kernel

theorem early4645 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 10205774681090000 := by
  have t := stage_sum front4645_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4645_1_0_any (front4645_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4645_2_0_any (front4645_2_1_any none) (front4645_2_2_any none) (front4645_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4645_3_0_any (front4645_3_1_any none) (front4645_3_2_any none) (front4645_3_3_any none) (front4645_3_4_any none) (front4645_3_5_any none) (front4645_3_6_any none) (front4645_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4645 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 204802400371379412257663161875 ⟨2,4,2,2⟩ none none none :=
  strict_of early4645 (by decide +kernel)
theorem dead4645 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨2,4,2,2⟩ none none none :=
  certified good4645 later4645 strict4645

theorem early4919 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 10198277477090000 := by
  have t := stage_sum front4645_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4645_1_0_any (front4645_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4645_2_0_any (front4645_2_1_any none) (front4645_2_2_any none) (front4645_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4645_3_0_any (front4645_3_1_any none) (front4645_3_2_any none) (front4645_3_3_any none) (front4645_3_4_any none) (front4645_3_5_any none) (front4645_3_6_any none) (front4645_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4919 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 204802400371379412257663161875 ⟨3,4,2,1⟩ none none none :=
  strict_of early4919 (by decide +kernel)
theorem dead4919 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,4,2,1⟩ none none none :=
  certified good4645 later4645 strict4919

theorem early7050 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,3,2⟩ none none none ≤ 10143811311050000 := by
  have t := stage_sum front4645_0_0_2332 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4645_1_0_any (front4645_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4645_2_0_any (front4645_2_1_any none) (front4645_2_2_any none) (front4645_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4645_3_0_any (front4645_3_1_any none) (front4645_3_2_any none) (front4645_3_3_any none) (front4645_3_4_any none) (front4645_3_5_any none) (front4645_3_6_any none) (front4645_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7050 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 204802400371379412257663161875 ⟨2,3,3,2⟩ none none none :=
  strict_of early7050 (by decide +kernel)
theorem dead7050 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨2,3,3,2⟩ none none none :=
  certified good4645 later4645 strict7050

theorem early7051 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,3,2⟩ none none none ≤ 10143811311050000 := by
  have t := stage_sum front4645_0_0_3232 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4645_1_0_any (front4645_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4645_2_0_any (front4645_2_1_any none) (front4645_2_2_any none) (front4645_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4645_3_0_any (front4645_3_1_any none) (front4645_3_2_any none) (front4645_3_3_any none) (front4645_3_4_any none) (front4645_3_5_any none) (front4645_3_6_any none) (front4645_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7051 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 204802400371379412257663161875 ⟨3,2,3,2⟩ none none none :=
  strict_of early7051 (by decide +kernel)
theorem dead7051 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,2,3,2⟩ none none none :=
  certified good4645 later4645 strict7051

theorem early7386 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,3,1⟩ none none none ≤ 10136314107050000 := by
  have t := stage_sum front4645_0_0_3331 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4645_1_0_any (front4645_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4645_2_0_any (front4645_2_1_any none) (front4645_2_2_any none) (front4645_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨961730,961730,782001,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4645_3_0_any (front4645_3_1_any none) (front4645_3_2_any none) (front4645_3_3_any none) (front4645_3_4_any none) (front4645_3_5_any none) (front4645_3_6_any none) (front4645_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7386 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨961730,961730,782001,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 204802400371379412257663161875 ⟨3,3,3,1⟩ none none none :=
  strict_of early7386 (by decide +kernel)
theorem dead7386 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨3,3,3,1⟩ none none none :=
  certified good4645 later4645 strict7386

end NDCSGeneral.Q3.Eleven
