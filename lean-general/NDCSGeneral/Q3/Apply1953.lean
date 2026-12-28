import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1953

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1953 : good (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1953 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 350157310167901203826209430000 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1953_0) (ticket_bound (by decide) verify1953_1) (ticket_bound (by decide) verify1953_2) (ticket_bound (by decide) verify1953_3) (ticket_bound (by decide) verify1953_4) (ticket_bound (by decide) verify1953_5) (ticket_bound (by decide) verify1953_6) (ticket_bound (by decide) verify1953_7) (ticket_bound (by decide) verify1953_8) (ticket_bound (by decide) verify1953_9) (ticket_bound (by decide) verify1953_10) (ticket_bound (by decide) verify1953_11) (ticket_bound (by decide) verify1953_12) (ticket_bound (by decide) verify1953_13) (ticket_bound (by decide) verify1953_14) (ticket_bound (by decide) verify1953_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1953_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 5844265851060000 := by apply early_test; decide +kernel

theorem front1953_1_0_4411 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 5151077099675000 := by apply early_test; decide +kernel

theorem front1953_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1073072206245000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1073072206245000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 2763238394235000 := by apply early_test; decide +kernel

theorem front1953_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 709379700135000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 709379700135000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 492745211735000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 492745211735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 83972015865000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 83972015865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 2337577628422500 := by apply early_test; decide +kernel

theorem front1953_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 567991456307500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 567991456307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 395794666787500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 395794666787500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 65403380662500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 65403380662500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 419011679242500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 419011679242500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 69670911007500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 69670911007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 47974517327500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 47974517327500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 6129016522500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 6129016522500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1953_1_0_4312 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩) [] [13] ≤ 4944026619675000 := by apply early_test; decide +kernel

theorem front1953_1_0_4321 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩) [] [13] ≤ 4913064528515000 := by apply early_test; decide +kernel

theorem front1953_1_0_3412 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩) [] [13] ≤ 4545563619675000 := by apply early_test; decide +kernel

theorem front1953_1_0_3421 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩) [] [13] ≤ 4514601528515000 := by apply early_test; decide +kernel

theorem early1953 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none ≤ 20027303735230000 := by
  have t := stage_sum front1953_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front1953_1_0_4411 (front1953_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1953_2_0_any (front1953_2_1_any none) (front1953_2_2_any none) (front1953_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1953_3_0_any (front1953_3_1_any none) (front1953_3_2_any none) (front1953_3_3_any none) (front1953_3_4_any none) (front1953_3_5_any none) (front1953_3_6_any none) (front1953_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1953 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350157310167901203826209430000 ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early1953 (by decide +kernel)
theorem dead1953 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good1953 later1953 strict1953

theorem early6210 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none ≤ 19820253255230000 := by
  have t := stage_sum front1953_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩)) front1953_1_0_4312 (front1953_1_1_any (some ⟨4,3,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1953_2_0_any (front1953_2_1_any none) (front1953_2_2_any none) (front1953_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1953_3_0_any (front1953_3_1_any none) (front1953_3_2_any none) (front1953_3_3_any none) (front1953_3_4_any none) (front1953_3_5_any none) (front1953_3_6_any none) (front1953_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6210 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350157310167901203826209430000 ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  strict_of early6210 (by decide +kernel)
theorem dead6210 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  certified good1953 later1953 strict6210

theorem early6896 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none ≤ 19789291164070000 := by
  have t := stage_sum front1953_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩)) front1953_1_0_4321 (front1953_1_1_any (some ⟨4,3,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1953_2_0_any (front1953_2_1_any none) (front1953_2_2_any none) (front1953_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1953_3_0_any (front1953_3_1_any none) (front1953_3_2_any none) (front1953_3_3_any none) (front1953_3_4_any none) (front1953_3_5_any none) (front1953_3_6_any none) (front1953_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6896 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350157310167901203826209430000 ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  strict_of early6896 (by decide +kernel)
theorem dead6896 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  certified good1953 later1953 strict6896

theorem early14002 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none ≤ 19421790255230000 := by
  have t := stage_sum front1953_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩)) front1953_1_0_3412 (front1953_1_1_any (some ⟨3,4,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1953_2_0_any (front1953_2_1_any none) (front1953_2_2_any none) (front1953_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1953_3_0_any (front1953_3_1_any none) (front1953_3_2_any none) (front1953_3_3_any none) (front1953_3_4_any none) (front1953_3_5_any none) (front1953_3_6_any none) (front1953_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict14002 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350157310167901203826209430000 ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  strict_of early14002 (by decide +kernel)
theorem dead14002 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  certified good1953 later1953 strict14002

theorem early14399 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none ≤ 19390828164070000 := by
  have t := stage_sum front1953_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩)) front1953_1_0_3421 (front1953_1_1_any (some ⟨3,4,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1953_2_0_any (front1953_2_1_any none) (front1953_2_2_any none) (front1953_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1300000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1953_3_0_any (front1953_3_1_any none) (front1953_3_2_any none) (front1953_3_3_any none) (front1953_3_4_any none) (front1953_3_5_any none) (front1953_3_6_any none) (front1953_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict14399 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1300000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350157310167901203826209430000 ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  strict_of early14399 (by decide +kernel)
theorem dead14399 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  certified good1953 later1953 strict14399

end NDCSGeneral.Q3.Eleven
