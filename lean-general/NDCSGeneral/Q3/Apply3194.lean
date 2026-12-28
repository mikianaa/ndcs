import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes3194

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good3194 : good (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later3194 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 6472818901814365630543314625 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify3194_0) (ticket_bound (by decide) verify3194_1) (ticket_bound (by decide) verify3194_2) (ticket_bound (by decide) verify3194_3) (ticket_bound (by decide) verify3194_4) (ticket_bound (by decide) verify3194_5) (ticket_bound (by decide) verify3194_6) (ticket_bound (by decide) verify3194_7) (ticket_bound (by decide) verify3194_8) (ticket_bound (by decide) verify3194_9) (ticket_bound (by decide) verify3194_10) (ticket_bound (by decide) verify3194_11) (ticket_bound (by decide) verify3194_12) (ticket_bound (by decide) verify3194_13) (ticket_bound (by decide) verify3194_14) (ticket_bound (by decide) verify3194_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front3194_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 91934757096000 := by apply early_test; decide +kernel

theorem front3194_1_0_3313 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩) [] [13] ≤ 74413134315000 := by apply early_test; decide +kernel

theorem front3194_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 18258013345000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 18258013345000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 48536480343000 := by apply early_test; decide +kernel

theorem front3194_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 14036248509000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 14036248509000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 10118730633000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 10118730633000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1864357955000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1864357955000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 41487547999500 := by apply early_test; decide +kernel

theorem front3194_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 11262410122500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 11262410122500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 8124314020500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 8124314020500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1451487137500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1451487137500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 7595915467500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 7595915467500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1354469998500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1354469998500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 983557672500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 983557672500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 135469757500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 135469757500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3194_1_0_3331 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩) [] [13] ≤ 73980114871000 := by apply early_test; decide +kernel

theorem front3194_1_0_2422 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩) [] [13] ≤ 73547883955000 := by apply early_test; decide +kernel

theorem front3194_1_0_3322 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩) [] [13] ≤ 72261133555000 := by apply early_test; decide +kernel

theorem front3194_1_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 64106254771000 := by apply early_test; decide +kernel

theorem early3194 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none ≤ 331556894372000 := by
  have t := stage_sum front3194_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩)) front3194_1_0_3313 (front3194_1_1_any (some ⟨3,3,1,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3194_2_0_any (front3194_2_1_any none) (front3194_2_2_any none) (front3194_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3194_3_0_any (front3194_3_1_any none) (front3194_3_2_any none) (front3194_3_3_any none) (front3194_3_4_any none) (front3194_3_5_any none) (front3194_3_6_any none) (front3194_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3194 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6472818901814365630543314625 ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  strict_of early3194 (by decide +kernel)
theorem dead3194 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,3,1,3⟩) none none :=
  certified good3194 later3194 strict3194

theorem early3683 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none ≤ 331123874928000 := by
  have t := stage_sum front3194_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩)) front3194_1_0_3331 (front3194_1_1_any (some ⟨3,3,3,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3194_2_0_any (front3194_2_1_any none) (front3194_2_2_any none) (front3194_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3194_3_0_any (front3194_3_1_any none) (front3194_3_2_any none) (front3194_3_3_any none) (front3194_3_4_any none) (front3194_3_5_any none) (front3194_3_6_any none) (front3194_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3683 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6472818901814365630543314625 ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  strict_of early3683 (by decide +kernel)
theorem dead3683 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,3,3,1⟩) none none :=
  certified good3194 later3194 strict3683

theorem early4130 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none ≤ 330691644012000 := by
  have t := stage_sum front3194_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩)) front3194_1_0_2422 (front3194_1_1_any (some ⟨2,4,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3194_2_0_any (front3194_2_1_any none) (front3194_2_2_any none) (front3194_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3194_3_0_any (front3194_3_1_any none) (front3194_3_2_any none) (front3194_3_3_any none) (front3194_3_4_any none) (front3194_3_5_any none) (front3194_3_6_any none) (front3194_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4130 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6472818901814365630543314625 ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none :=
  strict_of early4130 (by decide +kernel)
theorem dead4130 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none :=
  certified good3194 later3194 strict4130

theorem early5645 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none ≤ 329404893612000 := by
  have t := stage_sum front3194_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩)) front3194_1_0_3322 (front3194_1_1_any (some ⟨3,3,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3194_2_0_any (front3194_2_1_any none) (front3194_2_2_any none) (front3194_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3194_3_0_any (front3194_3_1_any none) (front3194_3_2_any none) (front3194_3_3_any none) (front3194_3_4_any none) (front3194_3_5_any none) (front3194_3_6_any none) (front3194_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5645 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6472818901814365630543314625 ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none :=
  strict_of early5645 (by decide +kernel)
theorem dead5645 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,3,2,2⟩) none none :=
  certified good3194 later3194 strict5645

theorem early14435 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none ≤ 321250014828000 := by
  have t := stage_sum front3194_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front3194_1_0_1153 (front3194_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3194_2_0_any (front3194_2_1_any none) (front3194_2_2_any none) (front3194_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨25236,30000,21484,26037⟩ (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3194_3_0_any (front3194_3_1_any none) (front3194_3_2_any none) (front3194_3_3_any none) (front3194_3_4_any none) (front3194_3_5_any none) (front3194_3_6_any none) (front3194_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict14435 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨25236,30000,21484,26037⟩ (four ⟨20,20,31,50⟩ ⟨26,26,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 6472818901814365630543314625 ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early14435 (by decide +kernel)
theorem dead14435 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good3194 later3194 strict14435

end NDCSGeneral.Q3.Eleven
