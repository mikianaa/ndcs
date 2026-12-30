import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30001

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30001 : good (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30001 : sumPrice ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ ⟨100000,88590,65109,79805⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 19662575455026204424736843750 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ ⟨100000,88590,65109,79805⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30001_0) (ticket_bound (by decide) verify30001_1) (ticket_bound (by decide) verify30001_2) (ticket_bound (by decide) verify30001_3) (ticket_bound (by decide) verify30001_4) (ticket_bound (by decide) verify30001_5) (ticket_bound (by decide) verify30001_6) (ticket_bound (by decide) verify30001_7) (ticket_bound (by decide) verify30001_8) (ticket_bound (by decide) verify30001_9) (ticket_bound (by decide) verify30001_10) (ticket_bound (by decide) verify30001_11) (ticket_bound (by decide) verify30001_12) (ticket_bound (by decide) verify30001_13) (ticket_bound (by decide) verify30001_14) (ticket_bound (by decide) verify30001_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30001_0_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 281348187120000 := by apply early_test; decide +kernel

theorem front30001_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 187072678910000 := by apply early_test; decide +kernel

theorem front30001_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 52983638370000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 52983638370000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 147359093660000 := by apply early_test; decide +kernel

theorem front30001_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 42461139700000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 42461139700000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 30873839060000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 30873839060000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 5663848180000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 5663848180000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 126453401405000 := by apply early_test; decide +kernel

theorem front30001_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 34050333645000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 34050333645000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 24788130225000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 24788130225000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 4410931985000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 4410931985000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 22972022045000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 22972022045000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 4077764445000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 4077764445000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 3051136665000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 3051136665000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30001_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 412921505000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 412921505000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early5235 : frontPrice ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ ⟨100000,88590,65109,79805⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ none none none ≤ 967979066920000 := by
  have t := stage_sum front30001_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front30001_1_0_any (front30001_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30001_2_0_any (front30001_2_1_any none) (front30001_2_2_any none) (front30001_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨100000,88590,65109,79805⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30001_3_0_any (front30001_3_1_any none) (front30001_3_2_any none) (front30001_3_3_any none) (front30001_3_4_any none) (front30001_3_5_any none) (front30001_3_6_any none) (front30001_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5235 : Strict ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ ⟨100000,88590,65109,79805⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 19662575455026204424736843750 ⟨1,1,3,5⟩ none none none :=
  strict_of early5235 (by decide +kernel)
theorem dead5235 : Dead ⟨2,4,6,6⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ none none none :=
  certified good30001 later30001 strict5235


end NDCSGeneral.Q3.Fourteen
