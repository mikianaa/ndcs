import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2861

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2861 : good (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2861 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 205622467975548549966458021250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2861_0) (ticket_bound (by decide) verify2861_1) (ticket_bound (by decide) verify2861_2) (ticket_bound (by decide) verify2861_3) (ticket_bound (by decide) verify2861_4) (ticket_bound (by decide) verify2861_5) (ticket_bound (by decide) verify2861_6) (ticket_bound (by decide) verify2861_7) (ticket_bound (by decide) verify2861_8) (ticket_bound (by decide) verify2861_9) (ticket_bound (by decide) verify2861_10) (ticket_bound (by decide) verify2861_11) (ticket_bound (by decide) verify2861_12) (ticket_bound (by decide) verify2861_13) (ticket_bound (by decide) verify2861_14) (ticket_bound (by decide) verify2861_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2861_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 3197645234160000 := by apply early_test; decide +kernel

theorem front2861_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 2037449175840000 := by apply early_test; decide +kernel

theorem front2861_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 484762863520000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 484762863520000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1615401887395000 := by apply early_test; decide +kernel

theorem front2861_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 393361701795000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 393361701795000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 319327274780000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 319327274780000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 52443683010000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 52443683010000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1373538737815000 := by apply early_test; decide +kernel

theorem front2861_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 312137080260000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 312137080260000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 257055093275000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 257055093275000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 40857108635000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 40857108635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 238271135935000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 238271135935000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 37772186105000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 37772186105000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 31647605195000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 31647605195000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3838038275000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3838038275000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2861_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 3178193344560000 := by apply early_test; decide +kernel

theorem front2861_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 3047679566880000 := by apply early_test; decide +kernel

theorem front2861_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 3041495102880000 := by apply early_test; decide +kernel

theorem early2861 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 10395508805995000 := by
  have t := stage_sum front2861_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2861_1_0_any (front2861_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2861_2_0_any (front2861_2_1_any none) (front2861_2_2_any none) (front2861_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2861_3_0_any (front2861_3_1_any none) (front2861_3_2_any none) (front2861_3_3_any none) (front2861_3_4_any none) (front2861_3_5_any none) (front2861_3_6_any none) (front2861_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2861 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205622467975548549966458021250 ⟨4,4,1,1⟩ none none none :=
  strict_of early2861 (by decide +kernel)
theorem dead2861 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨4,4,1,1⟩ none none none :=
  certified good2861 later2861 strict2861

theorem early3555 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 10376056916395000 := by
  have t := stage_sum front2861_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2861_1_0_any (front2861_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2861_2_0_any (front2861_2_1_any none) (front2861_2_2_any none) (front2861_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2861_3_0_any (front2861_3_1_any none) (front2861_3_2_any none) (front2861_3_3_any none) (front2861_3_4_any none) (front2861_3_5_any none) (front2861_3_6_any none) (front2861_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3555 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205622467975548549966458021250 ⟨3,4,1,2⟩ none none none :=
  strict_of early3555 (by decide +kernel)
theorem dead3555 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨3,4,1,2⟩ none none none :=
  certified good2861 later2861 strict3555

theorem early8485 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 10245543138715000 := by
  have t := stage_sum front2861_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2861_1_0_any (front2861_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2861_2_0_any (front2861_2_1_any none) (front2861_2_2_any none) (front2861_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2861_3_0_any (front2861_3_1_any none) (front2861_3_2_any none) (front2861_3_3_any none) (front2861_3_4_any none) (front2861_3_5_any none) (front2861_3_6_any none) (front2861_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8485 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205622467975548549966458021250 ⟨2,4,2,2⟩ none none none :=
  strict_of early8485 (by decide +kernel)
theorem dead8485 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2,4,2,2⟩ none none none :=
  certified good2861 later2861 strict8485

theorem early8707 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 10239358674715000 := by
  have t := stage_sum front2861_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2861_1_0_any (front2861_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2861_2_0_any (front2861_2_1_any none) (front2861_2_2_any none) (front2861_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨966680,966130,790911,900000⟩ (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2861_3_0_any (front2861_3_1_any none) (front2861_3_2_any none) (front2861_3_3_any none) (front2861_3_4_any none) (front2861_3_5_any none) (front2861_3_6_any none) (front2861_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8707 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨966680,966130,790911,900000⟩ (four ⟨40,40,30,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 205622467975548549966458021250 ⟨3,4,2,1⟩ none none none :=
  strict_of early8707 (by decide +kernel)
theorem dead8707 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨3,4,2,1⟩ none none none :=
  certified good2861 later2861 strict8707

end NDCSGeneral.Q3.Eleven
