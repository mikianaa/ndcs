import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2615

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2615 : good (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2615 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 177384035441164870644997239375 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2615_0) (ticket_bound (by decide) verify2615_1) (ticket_bound (by decide) verify2615_2) (ticket_bound (by decide) verify2615_3) (ticket_bound (by decide) verify2615_4) (ticket_bound (by decide) verify2615_5) (ticket_bound (by decide) verify2615_6) (ticket_bound (by decide) verify2615_7) (ticket_bound (by decide) verify2615_8) (ticket_bound (by decide) verify2615_9) (ticket_bound (by decide) verify2615_10) (ticket_bound (by decide) verify2615_11) (ticket_bound (by decide) verify2615_12) (ticket_bound (by decide) verify2615_13) (ticket_bound (by decide) verify2615_14) (ticket_bound (by decide) verify2615_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2615_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 2922132925530000 := by apply early_test; decide +kernel

theorem front2615_1_0_2422 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩) [] [13] ≤ 2325481983110000 := by apply early_test; decide +kernel

theorem front2615_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 506638707640000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 506638707640000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1380441595685000 := by apply early_test; decide +kernel

theorem front2615_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 355735658915000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 355735658915000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 256740600165000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 256740600165000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 44130316235000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 44130316235000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1177035045422500 := by apply early_test; decide +kernel

theorem front2615_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 284760080247500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 284760080247500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 206290395962500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 206290395962500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 34367589587500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 34367589587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 209970435962500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 209970435962500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 34861589587500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 34861589587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 25061737022500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 25061737022500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3216778127500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3216778127500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2615_1_0_4222 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩) [] [13] ≤ 2325481983110000 := by apply early_test; decide +kernel

theorem front2615_1_0_1144 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 2098291518960000 := by apply early_test; decide +kernel

theorem front2615_1_0_2242 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩) [] [13] ≤ 2055967256460000 := by apply early_test; decide +kernel

theorem front2615_1_0_1243 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩) [] [13] ≤ 2040649193960000 := by apply early_test; decide +kernel

theorem front2615_1_0_2143 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩) [] [13] ≤ 2040649193960000 := by apply early_test; decide +kernel

theorem early2615 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none ≤ 9766865439200000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩)) front2615_1_0_2422 (front2615_1_1_any (some ⟨2,4,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2615 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none :=
  strict_of early2615 (by decide +kernel)
theorem dead2615 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,4,2,2⟩) none none :=
  certified good2615 later2615 strict2615

theorem early2616 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none ≤ 9766865439200000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩)) front2615_1_0_4222 (front2615_1_1_any (some ⟨4,2,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2616 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  strict_of early2616 (by decide +kernel)
theorem dead2616 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  certified good2615 later2615 strict2616

theorem early12077 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none ≤ 9539674975050000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front2615_1_0_1144 (front2615_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12077 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early12077 (by decide +kernel)
theorem dead12077 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good2615 later2615 strict12077

theorem early13528 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none ≤ 9497350712550000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩)) front2615_1_0_2242 (front2615_1_1_any (some ⟨2,2,4,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13528 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none :=
  strict_of early13528 (by decide +kernel)
theorem dead13528 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,2,4,2⟩) none none :=
  certified good2615 later2615 strict13528

theorem early13943 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none ≤ 9482032650050000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩)) front2615_1_0_1243 (front2615_1_1_any (some ⟨1,2,4,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13943 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none :=
  strict_of early13943 (by decide +kernel)
theorem dead13943 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,2,4,3⟩) none none :=
  certified good2615 later2615 strict13943

theorem early13944 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none ≤ 9482032650050000 := by
  have t := stage_sum front2615_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩)) front2615_1_0_2143 (front2615_1_1_any (some ⟨2,1,4,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2615_2_0_any (front2615_2_1_any none) (front2615_2_2_any none) (front2615_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨650000,650000,628859,943250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2615_3_0_any (front2615_3_1_any none) (front2615_3_2_any none) (front2615_3_3_any none) (front2615_3_4_any none) (front2615_3_5_any none) (front2615_3_6_any none) (front2615_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13944 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨650000,650000,628859,943250⟩ (four ⟨20,20,30,50⟩ ⟨30,30,40,40⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 177384035441164870644997239375 ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none :=
  strict_of early13944 (by decide +kernel)
theorem dead13944 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨2,1,4,3⟩) none none :=
  certified good2615 later2615 strict13944

end NDCSGeneral.Q3.Eleven
