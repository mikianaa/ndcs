import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30000

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30000 : good (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30000 : sumPrice ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 77505356860905129923675445625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30000_0) (ticket_bound (by decide) verify30000_1) (ticket_bound (by decide) verify30000_2) (ticket_bound (by decide) verify30000_3) (ticket_bound (by decide) verify30000_4) (ticket_bound (by decide) verify30000_5) (ticket_bound (by decide) verify30000_6) (ticket_bound (by decide) verify30000_7) (ticket_bound (by decide) verify30000_8) (ticket_bound (by decide) verify30000_9) (ticket_bound (by decide) verify30000_10) (ticket_bound (by decide) verify30000_11) (ticket_bound (by decide) verify30000_12) (ticket_bound (by decide) verify30000_13) (ticket_bound (by decide) verify30000_14) (ticket_bound (by decide) verify30000_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30000_0_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1106720016480000 := by apply early_test; decide +kernel

theorem front30000_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 737402079895000 := by apply early_test; decide +kernel

theorem front30000_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 206398316735000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 206398316735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 581446465845000 := by apply early_test; decide +kernel

theorem front30000_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 165340738005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 165340738005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 122311125445000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 122311125445000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 22100843625000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 22100843625000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 499262714757500 := by apply early_test; decide +kernel

theorem front30000_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 132624967122500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 132624967122500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 98159077262500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 98159077262500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 17213907567500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 17213907567500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 90964305177500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 90964305177500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 15913857942500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 15913857942500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 12120440242500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 12120440242500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30000_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1613312067500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1613312067500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early4188 : frontPrice ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ none none none ≤ 3809592168170000 := by
  have t := stage_sum front30000_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front30000_1_0_any (front30000_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30000_2_0_any (front30000_2_1_any none) (front30000_2_2_any none) (front30000_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ (weightAt ⟨400000,324800,255376,335775⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30000_3_0_any (front30000_3_1_any none) (front30000_3_2_any none) (front30000_3_3_any none) (front30000_3_4_any none) (front30000_3_5_any none) (front30000_3_6_any none) (front30000_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4188 : Strict ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ ⟨400000,324800,255376,335775⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 77505356860905129923675445625 ⟨1,1,3,5⟩ none none none :=
  strict_of early4188 (by decide +kernel)
theorem dead4188 : Dead ⟨2,4,6,6⟩ ⟨4,3,1,2⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ none none none :=
  certified good30000 later30000 strict4188


end NDCSGeneral.Q3.Fourteen
