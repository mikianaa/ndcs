import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes2971

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good2971 : good (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later2971 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 1907103187634323174529773125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify2971_0) (ticket_bound (by decide) verify2971_1) (ticket_bound (by decide) verify2971_2) (ticket_bound (by decide) verify2971_3) (ticket_bound (by decide) verify2971_4) (ticket_bound (by decide) verify2971_5) (ticket_bound (by decide) verify2971_6) (ticket_bound (by decide) verify2971_7) (ticket_bound (by decide) verify2971_8) (ticket_bound (by decide) verify2971_9) (ticket_bound (by decide) verify2971_10) (ticket_bound (by decide) verify2971_11) (ticket_bound (by decide) verify2971_12) (ticket_bound (by decide) verify2971_13) (ticket_bound (by decide) verify2971_14) (ticket_bound (by decide) verify2971_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front2971_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 26978371680000 := by apply early_test; decide +kernel

theorem front2971_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 18785591175000 := by apply early_test; decide +kernel

theorem front2971_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 4600573575000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 4600573575000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 14941654875000 := by apply early_test; decide +kernel

theorem front2971_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 3665077515000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 3665077515000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 2971786915000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 2971786915000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 499190805000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 499190805000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 12718792942500 := by apply early_test; decide +kernel

theorem front2971_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 2907454107500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 2907454107500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 2391433797500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 2391433797500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 388904172500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 388904172500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 2216622802500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 2216622802500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 359540007500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 359540007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 293701857500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 293701857500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 36534192500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 36534192500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front2971_0_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,1,3,3⟩) [] [] ≤ 26660953800000 := by apply early_test; decide +kernel

theorem front2971_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 26658620040000 := by apply early_test; decide +kernel

theorem front2971_0_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,3,3⟩) [] [] ≤ 25914946200000 := by apply early_test; decide +kernel

theorem front2971_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 25769696160000 := by apply early_test; decide +kernel

theorem front2971_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 25768635360000 := by apply early_test; decide +kernel

theorem early2971 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 93755230420000 := by
  have t := stage_sum front2971_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2971 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨3,3,1,3⟩ none none none :=
  strict_of early2971 (by decide +kernel)
theorem dead2971 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3,3,1,3⟩ none none none :=
  certified good2971 later2971 strict2971

theorem early4171 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,1,3,3⟩ none none none ≤ 93437812540000 := by
  have t := stage_sum front2971_0_0_3133 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4171 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨3,1,3,3⟩ none none none :=
  strict_of early4171 (by decide +kernel)
theorem dead4171 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3,1,3,3⟩ none none none :=
  certified good2971 later2971 strict4171

theorem early4181 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 93435478780000 := by
  have t := stage_sum front2971_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict4181 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨1,3,3,3⟩ none none none :=
  strict_of early4181 (by decide +kernel)
theorem dead4181 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1,3,3,3⟩ none none none :=
  certified good2971 later2971 strict4181

theorem early7311 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,3,3⟩ none none none ≤ 92691804940000 := by
  have t := stage_sum front2971_0_0_2233 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7311 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨2,2,3,3⟩ none none none :=
  strict_of early7311 (by decide +kernel)
theorem dead7311 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨2,2,3,3⟩ none none none :=
  certified good2971 later2971 strict7311

theorem early7888 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 92546554900000 := by
  have t := stage_sum front2971_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7888 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨3,2,2,3⟩ none none none :=
  strict_of early7888 (by decide +kernel)
theorem dead7888 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3,2,2,3⟩ none none none :=
  certified good2971 later2971 strict7888

theorem early7892 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 92545494100000 := by
  have t := stage_sum front2971_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front2971_1_0_any (front2971_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front2971_2_0_any (front2971_2_1_any none) (front2971_2_2_any none) (front2971_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨8941,8937,7299,9000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front2971_3_0_any (front2971_3_1_any none) (front2971_3_2_any none) (front2971_3_3_any none) (front2971_3_4_any none) (front2971_3_5_any none) (front2971_3_6_any none) (front2971_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7892 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨8941,8937,7299,9000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 1907103187634323174529773125 ⟨2,3,2,3⟩ none none none :=
  strict_of early7892 (by decide +kernel)
theorem dead7892 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨2,3,2,3⟩ none none none :=
  certified good2971 later2971 strict7892

end NDCSGeneral.Q3.Eleven
