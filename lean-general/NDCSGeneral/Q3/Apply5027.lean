import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5027

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5027 : good (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5027 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 20441294894317554870996329375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5027_0) (ticket_bound (by decide) verify5027_1) (ticket_bound (by decide) verify5027_2) (ticket_bound (by decide) verify5027_3) (ticket_bound (by decide) verify5027_4) (ticket_bound (by decide) verify5027_5) (ticket_bound (by decide) verify5027_6) (ticket_bound (by decide) verify5027_7) (ticket_bound (by decide) verify5027_8) (ticket_bound (by decide) verify5027_9) (ticket_bound (by decide) verify5027_10) (ticket_bound (by decide) verify5027_11) (ticket_bound (by decide) verify5027_12) (ticket_bound (by decide) verify5027_13) (ticket_bound (by decide) verify5027_14) (ticket_bound (by decide) verify5027_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5027_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 328510771680000 := by apply early_test; decide +kernel

theorem front5027_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 203112715260000 := by apply early_test; decide +kernel

theorem front5027_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 47320018330000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 47320018330000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 160687033990000 := by apply early_test; decide +kernel

theorem front5027_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 39046257390000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 39046257390000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 31944370710000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 31944370710000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 5005243530000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 5005243530000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 137040511715000 := by apply early_test; decide +kernel

theorem front5027_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 30993171855000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 30993171855000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 25706261105000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 25706261105000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3900027365000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3900027365000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 23827180475000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 23827180475000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3605601275000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3605601275000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 3157293545000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 3157293545000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 369325565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 369325565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5027_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 326742073320000 := by apply early_test; decide +kernel

theorem front5027_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 326287467480000 := by apply early_test; decide +kernel

theorem front5027_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 325508575080000 := by apply early_test; decide +kernel

theorem early5027 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 1044225783790000 := by
  have t := stage_sum front5027_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5027_1_0_any (front5027_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5027_2_0_any (front5027_2_1_any none) (front5027_2_2_any none) (front5027_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5027_3_0_any (front5027_3_1_any none) (front5027_3_2_any none) (front5027_3_3_any none) (front5027_3_4_any none) (front5027_3_5_any none) (front5027_3_6_any none) (front5027_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5027 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20441294894317554870996329375 ⟨4,4,1,1⟩ none none none :=
  strict_of early5027 (by decide +kernel)
theorem dead5027 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨4,4,1,1⟩ none none none :=
  certified good5027 later5027 strict5027

theorem early5717 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 1042457085430000 := by
  have t := stage_sum front5027_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5027_1_0_any (front5027_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5027_2_0_any (front5027_2_1_any none) (front5027_2_2_any none) (front5027_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5027_3_0_any (front5027_3_1_any none) (front5027_3_2_any none) (front5027_3_3_any none) (front5027_3_4_any none) (front5027_3_5_any none) (front5027_3_6_any none) (front5027_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5717 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20441294894317554870996329375 ⟨3,4,1,2⟩ none none none :=
  strict_of early5717 (by decide +kernel)
theorem dead5717 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨3,4,1,2⟩ none none none :=
  certified good5027 later5027 strict5717

theorem early5884 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 1042002479590000 := by
  have t := stage_sum front5027_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5027_1_0_any (front5027_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5027_2_0_any (front5027_2_1_any none) (front5027_2_2_any none) (front5027_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5027_3_0_any (front5027_3_1_any none) (front5027_3_2_any none) (front5027_3_3_any none) (front5027_3_4_any none) (front5027_3_5_any none) (front5027_3_6_any none) (front5027_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5884 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20441294894317554870996329375 ⟨2,4,2,2⟩ none none none :=
  strict_of early5884 (by decide +kernel)
theorem dead5884 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨2,4,2,2⟩ none none none :=
  certified good5027 later5027 strict5884

theorem early6202 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 1041223587190000 := by
  have t := stage_sum front5027_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5027_1_0_any (front5027_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5027_2_0_any (front5027_2_1_any none) (front5027_2_2_any none) (front5027_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨96063,96085,72576,90000⟩ (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5027_3_0_any (front5027_3_1_any none) (front5027_3_2_any none) (front5027_3_3_any none) (front5027_3_4_any none) (front5027_3_5_any none) (front5027_3_6_any none) (front5027_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6202 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨96063,96085,72576,90000⟩ (four ⟨40,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20441294894317554870996329375 ⟨3,4,2,1⟩ none none none :=
  strict_of early6202 (by decide +kernel)
theorem dead6202 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨3,4,2,1⟩ none none none :=
  certified good5027 later5027 strict6202

end NDCSGeneral.Q3.Eleven
