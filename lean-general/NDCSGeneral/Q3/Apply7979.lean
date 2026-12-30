import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7979

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7979 : good (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7979 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 11366102589463581666331743125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7979_0) (ticket_bound (by decide) verify7979_1) (ticket_bound (by decide) verify7979_2) (ticket_bound (by decide) verify7979_3) (ticket_bound (by decide) verify7979_4) (ticket_bound (by decide) verify7979_5) (ticket_bound (by decide) verify7979_6) (ticket_bound (by decide) verify7979_7) (ticket_bound (by decide) verify7979_8) (ticket_bound (by decide) verify7979_9) (ticket_bound (by decide) verify7979_10) (ticket_bound (by decide) verify7979_11) (ticket_bound (by decide) verify7979_12) (ticket_bound (by decide) verify7979_13) (ticket_bound (by decide) verify7979_14) (ticket_bound (by decide) verify7979_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7979_0_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,2,2⟩) [] [] ≤ 176671042080000 := by apply early_test; decide +kernel

theorem front7979_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 113451944515000 := by apply early_test; decide +kernel

theorem front7979_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 25747452510000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 25747452510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 91327178830000 := by apply early_test; decide +kernel

theorem front7979_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 20793307920000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 20793307920000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 17989696055000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 17989696055000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2793080875000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2793080875000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 76877734750000 := by apply early_test; decide +kernel

theorem front7979_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 16490853740000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 16490853740000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 14476774535000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 14476774535000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 2176056430000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 2176056430000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 13418557120000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 13418557120000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 2011757555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 2011757555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1778165555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1778165555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 204469930000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 204469930000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7979_0_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 176407300680000 := by apply early_test; decide +kernel

theorem front7979_0_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,1,2⟩) [] [] ≤ 176152045680000 := by apply early_test; decide +kernel

theorem front7979_0_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,2,1⟩) [] [] ≤ 175577092080000 := by apply early_test; decide +kernel

theorem early7979 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,2,2⟩ none none none ≤ 576208072400000 := by
  have t := stage_sum front7979_0_0_3322 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7979_1_0_any (front7979_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7979_2_0_any (front7979_2_1_any none) (front7979_2_2_any none) (front7979_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7979_3_0_any (front7979_3_1_any none) (front7979_3_2_any none) (front7979_3_3_any none) (front7979_3_4_any none) (front7979_3_5_any none) (front7979_3_6_any none) (front7979_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7979 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11366102589463581666331743125 ⟨3,3,2,2⟩ none none none :=
  strict_of early7979 (by decide +kernel)
theorem dead7979 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3,3,2,2⟩ none none none :=
  certified good7979 later7979 strict7979

theorem early8193 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 575944331000000 := by
  have t := stage_sum front7979_0_0_5311 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7979_1_0_any (front7979_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7979_2_0_any (front7979_2_1_any none) (front7979_2_2_any none) (front7979_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7979_3_0_any (front7979_3_1_any none) (front7979_3_2_any none) (front7979_3_3_any none) (front7979_3_4_any none) (front7979_3_5_any none) (front7979_3_6_any none) (front7979_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8193 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11366102589463581666331743125 ⟨5,3,1,1⟩ none none none :=
  strict_of early8193 (by decide +kernel)
theorem dead8193 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨5,3,1,1⟩ none none none :=
  certified good7979 later7979 strict8193

theorem early8377 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,1,2⟩ none none none ≤ 575689076000000 := by
  have t := stage_sum front7979_0_0_4312 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7979_1_0_any (front7979_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7979_2_0_any (front7979_2_1_any none) (front7979_2_2_any none) (front7979_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7979_3_0_any (front7979_3_1_any none) (front7979_3_2_any none) (front7979_3_3_any none) (front7979_3_4_any none) (front7979_3_5_any none) (front7979_3_6_any none) (front7979_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8377 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11366102589463581666331743125 ⟨4,3,1,2⟩ none none none :=
  strict_of early8377 (by decide +kernel)
theorem dead8377 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨4,3,1,2⟩ none none none :=
  certified good7979 later7979 strict8377

theorem early8747 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,2,1⟩ none none none ≤ 575114122400000 := by
  have t := stage_sum front7979_0_0_4321 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7979_1_0_any (front7979_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7979_2_0_any (front7979_2_1_any none) (front7979_2_2_any none) (front7979_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨50875,50886,40640,50000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7979_3_0_any (front7979_3_1_any none) (front7979_3_2_any none) (front7979_3_3_any none) (front7979_3_4_any none) (front7979_3_5_any none) (front7979_3_6_any none) (front7979_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8747 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨50875,50886,40640,50000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 11366102589463581666331743125 ⟨4,3,2,1⟩ none none none :=
  strict_of early8747 (by decide +kernel)
theorem dead8747 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨4,3,2,1⟩ none none none :=
  certified good7979 later7979 strict8747

end NDCSGeneral.Q3.Eleven
