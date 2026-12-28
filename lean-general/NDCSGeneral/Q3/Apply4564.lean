import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes4564

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good4564 : good (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later4564 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 957965405642712582091579149375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify4564_0) (ticket_bound (by decide) verify4564_1) (ticket_bound (by decide) verify4564_2) (ticket_bound (by decide) verify4564_3) (ticket_bound (by decide) verify4564_4) (ticket_bound (by decide) verify4564_5) (ticket_bound (by decide) verify4564_6) (ticket_bound (by decide) verify4564_7) (ticket_bound (by decide) verify4564_8) (ticket_bound (by decide) verify4564_9) (ticket_bound (by decide) verify4564_10) (ticket_bound (by decide) verify4564_11) (ticket_bound (by decide) verify4564_12) (ticket_bound (by decide) verify4564_13) (ticket_bound (by decide) verify4564_14) (ticket_bound (by decide) verify4564_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front4564_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 14439533540640000 := by apply early_test; decide +kernel

theorem front4564_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 9466594097610000 := by apply early_test; decide +kernel

theorem front4564_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 2291974906780000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 2291974906780000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 7542195493905000 := by apply early_test; decide +kernel

theorem front4564_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1860821911905000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1860821911905000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1483525686620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1483525686620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 248645031440000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 248645031440000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 6381452169322500 := by apply early_test; decide +kernel

theorem front4564_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1476111328177500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1476111328177500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 1193885410262500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 1193885410262500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 193724892702500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 193724892702500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 1106619193402500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 1106619193402500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 179098714382500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 179098714382500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 146690807942500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 146690807942500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 18210752862500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 18210752862500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front4564_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 13904549956440000 := by apply early_test; decide +kernel

theorem front4564_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 13796064990240000 := by apply early_test; decide +kernel

theorem front4564_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 13298224098120000 := by apply early_test; decide +kernel

theorem front4564_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 13714053720120000 := by apply early_test; decide +kernel

theorem early1345 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 48029083937955000 := by
  have t := stage_sum front4564_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4564_1_0_any (front4564_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4564_2_0_any (front4564_2_1_any none) (front4564_2_2_any none) (front4564_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4564_3_0_any (front4564_3_1_any none) (front4564_3_2_any none) (front4564_3_3_any none) (front4564_3_4_any none) (front4564_3_5_any none) (front4564_3_6_any none) (front4564_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1345 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957965405642712582091579149375 ⟨4,4,1,1⟩ none none none :=
  strict_of early1345 (by decide +kernel)
theorem dead1345 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4,4,1,1⟩ none none none :=
  certified good4564 later4564 strict1345

theorem early1689 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 47494100353755000 := by
  have t := stage_sum front4564_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4564_1_0_any (front4564_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4564_2_0_any (front4564_2_1_any none) (front4564_2_2_any none) (front4564_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4564_3_0_any (front4564_3_1_any none) (front4564_3_2_any none) (front4564_3_3_any none) (front4564_3_4_any none) (front4564_3_5_any none) (front4564_3_6_any none) (front4564_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1689 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957965405642712582091579149375 ⟨3,4,1,2⟩ none none none :=
  strict_of early1689 (by decide +kernel)
theorem dead1689 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨3,4,1,2⟩ none none none :=
  certified good4564 later4564 strict1689

theorem early4564 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 47385615387555000 := by
  have t := stage_sum front4564_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4564_1_0_any (front4564_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4564_2_0_any (front4564_2_1_any none) (front4564_2_2_any none) (front4564_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4564_3_0_any (front4564_3_1_any none) (front4564_3_2_any none) (front4564_3_3_any none) (front4564_3_4_any none) (front4564_3_5_any none) (front4564_3_6_any none) (front4564_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4564 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957965405642712582091579149375 ⟨1,3,3,3⟩ none none none :=
  strict_of early4564 (by decide +kernel)
theorem dead4564 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨1,3,3,3⟩ none none none :=
  certified good4564 later4564 strict4564

theorem early6517 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 46887774495435000 := by
  have t := stage_sum front4564_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4564_1_0_any (front4564_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4564_2_0_any (front4564_2_1_any none) (front4564_2_2_any none) (front4564_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4564_3_0_any (front4564_3_1_any none) (front4564_3_2_any none) (front4564_3_3_any none) (front4564_3_4_any none) (front4564_3_5_any none) (front4564_3_6_any none) (front4564_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6517 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957965405642712582091579149375 ⟨2,4,2,2⟩ none none none :=
  strict_of early6517 (by decide +kernel)
theorem dead6517 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨2,4,2,2⟩ none none none :=
  certified good4564 later4564 strict6517

theorem early6705 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 47303604117435000 := by
  have t := stage_sum front4564_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front4564_1_0_any (front4564_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front4564_2_0_any (front4564_2_1_any none) (front4564_2_2_any none) (front4564_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨4492985,4492985,3677814,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front4564_3_0_any (front4564_3_1_any none) (front4564_3_2_any none) (front4564_3_3_any none) (front4564_3_4_any none) (front4564_3_5_any none) (front4564_3_6_any none) (front4564_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6705 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨4492985,4492985,3677814,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957965405642712582091579149375 ⟨3,4,2,1⟩ none none none :=
  strict_of early6705 (by decide +kernel)
theorem dead6705 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨3,4,2,1⟩ none none none :=
  certified good4564 later4564 strict6705

end NDCSGeneral.Q3.Eleven
