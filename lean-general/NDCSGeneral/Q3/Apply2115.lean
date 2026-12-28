import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2115

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2115 : good (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2115 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 20701903480428787485274381875 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2115_0) (ticket_bound (by decide) verify2115_1) (ticket_bound (by decide) verify2115_2) (ticket_bound (by decide) verify2115_3) (ticket_bound (by decide) verify2115_4) (ticket_bound (by decide) verify2115_5) (ticket_bound (by decide) verify2115_6) (ticket_bound (by decide) verify2115_7) (ticket_bound (by decide) verify2115_8) (ticket_bound (by decide) verify2115_9) (ticket_bound (by decide) verify2115_10) (ticket_bound (by decide) verify2115_11) (ticket_bound (by decide) verify2115_12) (ticket_bound (by decide) verify2115_13) (ticket_bound (by decide) verify2115_14) (ticket_bound (by decide) verify2115_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2115_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 307344523200000 := by apply early_test; decide +kernel

theorem front2115_1_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩) [] [13] ≤ 147831722220000 := by apply early_test; decide +kernel

theorem front2115_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 49580090300000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 49580090300000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 162764511935000 := by apply early_test; decide +kernel

theorem front2115_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 40762121535000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 40762121535000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 31998698970000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 31998698970000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 5353989520000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 5353989520000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 138003769165000 := by apply early_test; decide +kernel

theorem front2115_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 32354670000000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 32354670000000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 25726561975000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 25726561975000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 4171137015000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 4171137015000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 23844285565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 23844285565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3856196455000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3856196455000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 3139245055000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 3139245055000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 392195695000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 392195695000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2115_1_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩) [] [13] ≤ 177192427490000 := by apply early_test; decide +kernel

theorem front2115_1_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩) [] [13] ≤ 176878026260000 := by apply early_test; decide +kernel

theorem front2115_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 294845328960000 := by apply early_test; decide +kernel

theorem front2115_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 204580656930000 := by apply early_test; decide +kernel

theorem front2115_1_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩) [] [13] ≤ 152826153155000 := by apply early_test; decide +kernel

theorem front2115_1_0_3331 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩) [] [13] ≤ 158833676820000 := by apply early_test; decide +kernel

theorem front2115_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 290424789720000 := by apply early_test; decide +kernel

theorem front2115_1_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩) [] [13] ≤ 145399873580000 := by apply early_test; decide +kernel

theorem front2115_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 281304057840000 := by apply early_test; decide +kernel

theorem front2115_0_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,1,3,3⟩) [] [] ≤ 286995011160000 := by apply early_test; decide +kernel

theorem front2115_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 291710505840000 := by apply early_test; decide +kernel

theorem front2115_1_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩) [] [13] ≤ 177008343330000 := by apply early_test; decide +kernel

theorem front2115_1_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩) [] [13] ≤ 176693942100000 := by apply early_test; decide +kernel

theorem front2115_1_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩) [] [13] ≤ 158349990695000 := by apply early_test; decide +kernel

theorem front2115_1_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 196119927185000 := by apply early_test; decide +kernel

theorem front2115_1_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩) [] [13] ≤ 149826321255000 := by apply early_test; decide +kernel

theorem front2115_1_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩) [] [13] ≤ 151712402660000 := by apply early_test; decide +kernel

theorem front2115_1_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 188262440145000 := by apply early_test; decide +kernel

theorem front2115_1_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩) [] [13] ≤ 174936858395000 := by apply early_test; decide +kernel

theorem front2115_1_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩) [] [13] ≤ 147394472615000 := by apply early_test; decide +kernel

theorem front2115_1_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩) [] [13] ≤ 175561941425000 := by apply early_test; decide +kernel

theorem front2115_1_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩) [] [13] ≤ 160470464700000 := by apply early_test; decide +kernel

theorem front2115_1_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩) [] [13] ≤ 167079371355000 := by apply early_test; decide +kernel

theorem front2115_1_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩) [] [13] ≤ 170721094440000 := by apply early_test; decide +kernel

theorem front2115_1_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩) [] [13] ≤ 157871487020000 := by apply early_test; decide +kernel

theorem front2115_1_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩) [] [13] ≤ 149620113890000 := by apply early_test; decide +kernel

theorem front2115_1_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩) [] [13] ≤ 166639666440000 := by apply early_test; decide +kernel

theorem front2115_1_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩) [] [13] ≤ 153253766055000 := by apply early_test; decide +kernel

theorem front2115_1_0_4222 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩) [] [13] ≤ 151475900615000 := by apply early_test; decide +kernel

theorem early1164 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,3,3,2⟩) none none ≤ 977123718605000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩)) front2115_1_0_2332 (front2115_1_1_any (some ⟨2,3,3,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1164 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,3,3,2⟩) none none :=
  strict_of early1164 (by decide +kernel)
theorem dead1164 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,3,3,2⟩) none none :=
  certified good2115 later2115 strict1164

theorem early1586 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,2,3,4⟩) none none ≤ 1006484423875000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩)) front2115_1_0_1234 (front2115_1_1_any (some ⟨1,2,3,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1586 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨1,2,3,4⟩) none none :=
  strict_of early1586 (by decide +kernel)
theorem dead1586 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨1,2,3,4⟩) none none :=
  certified good2115 later2115 strict1586

theorem early1791 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,2,4,3⟩) none none ≤ 1006170022645000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩)) front2115_1_0_1243 (front2115_1_1_any (some ⟨1,2,4,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1791 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨1,2,4,3⟩) none none :=
  strict_of early1791 (by decide +kernel)
theorem dead1791 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨1,2,4,3⟩) none none :=
  certified good2115 later2115 strict1791

theorem early2115 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 1021373459075000 := by
  have t := stage_sum front2115_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2115_1_0_any (front2115_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2115 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨3,4,1,2⟩ none none none :=
  strict_of early2115 (by decide +kernel)
theorem dead2115 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨3,4,1,2⟩ none none none :=
  certified good2115 later2115 strict2115

theorem early3559 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,2,2,4⟩) none none ≤ 982118149540000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,2,4⟩)) front2115_1_0_2224 (front2115_1_1_any (some ⟨2,2,2,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3559 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,2,2,4⟩) none none :=
  strict_of early3559 (by decide +kernel)
theorem dead3559 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,2,2,4⟩) none none :=
  certified good2115 later2115 strict3559

theorem early3627 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,3,3,1⟩) none none ≤ 988125673205000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,3,1⟩)) front2115_1_0_3331 (front2115_1_1_any (some ⟨3,3,3,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3627 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,3,3,1⟩) none none :=
  strict_of early3627 (by decide +kernel)
theorem dead3627 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,3,3,1⟩) none none :=
  certified good2115 later2115 strict3627

theorem early3712 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 1016952919835000 := by
  have t := stage_sum front2115_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2115_1_0_any (front2115_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3712 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨1,3,3,3⟩ none none none :=
  strict_of early3712 (by decide +kernel)
theorem dead3712 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨1,3,3,3⟩ none none none :=
  certified good2115 later2115 strict3712

theorem early4372 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,2,3,2⟩) none none ≤ 974691869965000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩)) front2115_1_0_3232 (front2115_1_1_any (some ⟨3,2,3,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4372 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,2,3,2⟩) none none :=
  strict_of early4372 (by decide +kernel)
theorem dead4372 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,2,3,2⟩) none none :=
  certified good2115 later2115 strict4372

theorem early4795 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 1007832187955000 := by
  have t := stage_sum front2115_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2115_1_0_any (front2115_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4795 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨2,4,2,2⟩ none none none :=
  strict_of early4795 (by decide +kernel)
theorem dead4795 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨2,4,2,2⟩ none none none :=
  certified good2115 later2115 strict4795

theorem early4913 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,1,3,3⟩ none none none ≤ 1013523141275000 := by
  have t := stage_sum front2115_0_0_3133 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2115_1_0_any (front2115_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4913 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨3,1,3,3⟩ none none none :=
  strict_of early4913 (by decide +kernel)
theorem dead4913 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨3,1,3,3⟩ none none none :=
  certified good2115 later2115 strict4913

theorem early5119 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 1018238635955000 := by
  have t := stage_sum front2115_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2115_1_0_any (front2115_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5119 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨3,4,2,1⟩ none none none :=
  strict_of early5119 (by decide +kernel)
theorem dead5119 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨3,4,2,1⟩ none none none :=
  certified good2115 later2115 strict5119

theorem early5123 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,1,3,4⟩) none none ≤ 1006300339715000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,3,4⟩)) front2115_1_0_2134 (front2115_1_1_any (some ⟨2,1,3,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5123 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,1,3,4⟩) none none :=
  strict_of early5123 (by decide +kernel)
theorem dead5123 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,1,3,4⟩) none none :=
  certified good2115 later2115 strict5123

theorem early5322 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,1,4,3⟩) none none ≤ 1005985938485000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,1,4,3⟩)) front2115_1_0_2143 (front2115_1_1_any (some ⟨2,1,4,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5322 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,1,4,3⟩) none none :=
  strict_of early5322 (by decide +kernel)
theorem dead5322 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,1,4,3⟩) none none :=
  certified good2115 later2115 strict5322

theorem early6135 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,4,2,2⟩) none none ≤ 987641987080000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,4,2,2⟩)) front2115_1_0_2422 (front2115_1_1_any (some ⟨2,4,2,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6135 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,4,2,2⟩) none none :=
  strict_of early6135 (by decide +kernel)
theorem dead6135 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,4,2,2⟩) none none :=
  certified good2115 later2115 strict6135

theorem early7135 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none ≤ 1025411923570000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front2115_1_0_4411 (front2115_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7135 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early7135 (by decide +kernel)
theorem dead7135 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good2115 later2115 strict7135

theorem early7194 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,3,2,3⟩) none none ≤ 979118317640000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩)) front2115_1_0_2323 (front2115_1_1_any (some ⟨2,3,2,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7194 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,3,2,3⟩) none none :=
  strict_of early7194 (by decide +kernel)
theorem dead7194 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,3,2,3⟩) none none :=
  certified good2115 later2115 strict7194

theorem early7209 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,2,4,2⟩) none none ≤ 981004399045000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩)) front2115_1_0_2242 (front2115_1_1_any (some ⟨2,2,4,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7209 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,2,4,2⟩) none none :=
  strict_of early7209 (by decide +kernel)
theorem dead7209 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,2,4,2⟩) none none :=
  certified good2115 later2115 strict7209

theorem early8728 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none ≤ 1017554436530000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front2115_1_0_5311 (front2115_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8728 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early8728 (by decide +kernel)
theorem dead8728 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good2115 later2115 strict8728

theorem early8821 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,4,2,1⟩) none none ≤ 1004228854780000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩)) front2115_1_0_3421 (front2115_1_1_any (some ⟨3,4,2,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8821 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,4,2,1⟩) none none :=
  strict_of early8821 (by decide +kernel)
theorem dead8821 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,4,2,1⟩) none none :=
  certified good2115 later2115 strict8821

theorem early8904 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,2,2,3⟩) none none ≤ 976686469000000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩)) front2115_1_0_3223 (front2115_1_1_any (some ⟨3,2,2,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8904 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,2,2,3⟩) none none :=
  strict_of early8904 (by decide +kernel)
theorem dead8904 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,2,2,3⟩) none none :=
  certified good2115 later2115 strict8904

theorem early9787 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,4,1,2⟩) none none ≤ 1004853937810000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩)) front2115_1_0_3412 (front2115_1_1_any (some ⟨3,4,1,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9787 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,4,1,2⟩) none none :=
  strict_of early9787 (by decide +kernel)
theorem dead9787 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,4,1,2⟩) none none :=
  certified good2115 later2115 strict9787

theorem early10270 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨1,3,3,3⟩) none none ≤ 989762461085000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,3,3,3⟩)) front2115_1_0_1333 (front2115_1_1_any (some ⟨1,3,3,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10270 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨1,3,3,3⟩) none none :=
  strict_of early10270 (by decide +kernel)
theorem dead10270 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨1,3,3,3⟩) none none :=
  certified good2115 later2115 strict10270

theorem early10438 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,3,2,1⟩) none none ≤ 996371367740000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩)) front2115_1_0_4321 (front2115_1_1_any (some ⟨4,3,2,1⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10438 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨4,3,2,1⟩) none none :=
  strict_of early10438 (by decide +kernel)
theorem dead10438 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨4,3,2,1⟩) none none :=
  certified good2115 later2115 strict10438

theorem early11350 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,3,1,2⟩) none none ≤ 1000013090825000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩)) front2115_1_0_4312 (front2115_1_1_any (some ⟨4,3,1,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11350 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨4,3,1,2⟩) none none :=
  strict_of early11350 (by decide +kernel)
theorem dead11350 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨4,3,1,2⟩) none none :=
  certified good2115 later2115 strict11350

theorem early11734 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,1,3,3⟩) none none ≤ 987163483405000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,1,3,3⟩)) front2115_1_0_3133 (front2115_1_1_any (some ⟨3,1,3,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11734 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,1,3,3⟩) none none :=
  strict_of early11734 (by decide +kernel)
theorem dead11734 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,1,3,3⟩) none none :=
  certified good2115 later2115 strict11734

theorem early12453 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨2,2,3,3⟩) none none ≤ 978912110275000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩)) front2115_1_0_2233 (front2115_1_1_any (some ⟨2,2,3,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12453 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨2,2,3,3⟩) none none :=
  strict_of early12453 (by decide +kernel)
theorem dead12453 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨2,2,3,3⟩) none none :=
  certified good2115 later2115 strict12453

theorem early12574 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,3,1,3⟩) none none ≤ 995931662825000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,1,3⟩)) front2115_1_0_3313 (front2115_1_1_any (some ⟨3,3,1,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12574 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,3,1,3⟩) none none :=
  strict_of early12574 (by decide +kernel)
theorem dead12574 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,3,1,3⟩) none none :=
  certified good2115 later2115 strict12574

theorem early12823 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨3,3,2,2⟩) none none ≤ 982545762440000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,3,2,2⟩)) front2115_1_0_3322 (front2115_1_1_any (some ⟨3,3,2,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12823 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨3,3,2,2⟩) none none :=
  strict_of early12823 (by decide +kernel)
theorem dead12823 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨3,3,2,2⟩) none none :=
  certified good2115 later2115 strict12823

theorem early13254 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ (some ⟨4,2,2,2⟩) none none ≤ 980767897000000 := by
  have t := stage_sum front2115_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩)) front2115_1_0_4222 (front2115_1_1_any (some ⟨4,2,2,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2115_2_0_any (front2115_2_1_any none) (front2115_2_2_any none) (front2115_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ (weightAt ⟨98640,96448,79299,99000⟩ (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2115_3_0_any (front2115_3_1_any none) (front2115_3_2_any none) (front2115_3_3_any none) (front2115_3_4_any none) (front2115_3_5_any none) (front2115_3_6_any none) (front2115_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13254 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨98640,96448,79299,99000⟩ (four ⟨42,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20701903480428787485274381875 ⟨4,4,1,1⟩ (some ⟨4,2,2,2⟩) none none :=
  strict_of early13254 (by decide +kernel)
theorem dead13254 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,2,2,3⟩ ⟨4,4,1,1⟩ (some ⟨4,2,2,2⟩) none none :=
  certified good2115 later2115 strict13254

end NDCSGeneral.Q3.Eleven
