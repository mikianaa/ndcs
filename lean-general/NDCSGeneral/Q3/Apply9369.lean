import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9369

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9369 : good (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9369 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ ⟨15884,20000,11737,14311⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 3582861854867186516343430625 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ ⟨15884,20000,11737,14311⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9369_0) (ticket_bound (by decide) verify9369_1) (ticket_bound (by decide) verify9369_2) (ticket_bound (by decide) verify9369_3) (ticket_bound (by decide) verify9369_4) (ticket_bound (by decide) verify9369_5) (ticket_bound (by decide) verify9369_6) (ticket_bound (by decide) verify9369_7) (ticket_bound (by decide) verify9369_8) (ticket_bound (by decide) verify9369_9) (ticket_bound (by decide) verify9369_10) (ticket_bound (by decide) verify9369_11) (ticket_bound (by decide) verify9369_12) (ticket_bound (by decide) verify9369_13) (ticket_bound (by decide) verify9369_14) (ticket_bound (by decide) verify9369_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9369_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 50861116800000 := by apply early_test; decide +kernel

theorem front9369_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 33878062400000 := by apply early_test; decide +kernel

theorem front9369_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 9628996520000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 9628996520000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 26578102260000 := by apply early_test; decide +kernel

theorem front9369_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 7709228000000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 7709228000000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 5625515220000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 5625515220000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1032105020000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1032105020000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 22843734300000 := by apply early_test; decide +kernel

theorem front9369_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 6184977650000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 6184977650000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 4518161760000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 4518161760000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 803881710000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 803881710000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 4187249100000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 4187249100000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 743169650000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 743169650000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 559675920000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 559675920000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9369_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 75336990000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 75336990000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early9369 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ ⟨15884,20000,11737,14311⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ none none none ≤ 175229313300000 := by
  have t := stage_sum front9369_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9369_1_0_any (front9369_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9369_2_0_any (front9369_2_1_any none) (front9369_2_2_any none) (front9369_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ (weightAt ⟨15884,20000,11737,14311⟩ (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9369_3_0_any (front9369_3_1_any none) (front9369_3_2_any none) (front9369_3_3_any none) (front9369_3_4_any none) (front9369_3_5_any none) (front9369_3_6_any none) (front9369_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9369 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ ⟨15884,20000,11737,14311⟩ (four ⟨20,20,30,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 3582861854867186516343430625 ⟨1,1,3,5⟩ none none none :=
  strict_of early9369 (by decide +kernel)
theorem dead9369 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ ⟨1,1,3,5⟩ none none none :=
  certified good9369 later9369 strict9369

end NDCSGeneral.Q3.Eleven
