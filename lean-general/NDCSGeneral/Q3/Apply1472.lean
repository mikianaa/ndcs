import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1472

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1472 : good (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1472 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 20946994500515957227586056250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1472_0) (ticket_bound (by decide) verify1472_1) (ticket_bound (by decide) verify1472_2) (ticket_bound (by decide) verify1472_3) (ticket_bound (by decide) verify1472_4) (ticket_bound (by decide) verify1472_5) (ticket_bound (by decide) verify1472_6) (ticket_bound (by decide) verify1472_7) (ticket_bound (by decide) verify1472_8) (ticket_bound (by decide) verify1472_9) (ticket_bound (by decide) verify1472_10) (ticket_bound (by decide) verify1472_11) (ticket_bound (by decide) verify1472_12) (ticket_bound (by decide) verify1472_13) (ticket_bound (by decide) verify1472_14) (ticket_bound (by decide) verify1472_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1472_0_0_4411 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,4,1,1⟩) [] [] ≤ 325139204520000 := by apply early_test; decide +kernel

theorem front1472_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 206957985975000 := by apply early_test; decide +kernel

theorem front1472_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 49121381595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 49121381595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 164690488515000 := by apply early_test; decide +kernel

theorem front1472_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 40580311635000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 40580311635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 32712143155000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 32712143155000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 5241283175000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 5241283175000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 140384353067500 := by apply early_test; decide +kernel

theorem front1472_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 32200954957500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 32200954957500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 26313090322500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 26313090322500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 4084110062500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 4084110062500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 24388846607500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 24388846607500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3775799287500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3775799287500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 3222165742500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 3222165742500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 388019682500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 388019682500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1472_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 312188295120000 := by apply early_test; decide +kernel

theorem front1472_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 322226221200000 := by apply early_test; decide +kernel

theorem front1472_0_0_3511 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,5,1,1⟩) [] [] ≤ 392520398400000 := by apply early_test; decide +kernel

theorem front1472_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 206957985975000 := by apply early_test; decide +kernel

theorem front1472_2_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 (some ⟨2,2,3,3⟩) [] [17, 13] ≤ 103819233495000 := by apply early_test; decide +kernel

theorem front1472_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 311884747200000 := by apply early_test; decide +kernel

theorem front1472_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 206954485335000 := by apply early_test; decide +kernel

theorem front1472_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 206956235655000 := by apply early_test; decide +kernel

theorem early1472 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,4,1,1⟩ none none none ≤ 1059200138300000 := by
  have t := stage_sum front1472_0_0_4411 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1472_1_0_any (front1472_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1472_2_0_any (front1472_2_1_any none) (front1472_2_2_any none) (front1472_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1472 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨4,4,1,1⟩ none none none :=
  strict_of early1472 (by decide +kernel)
theorem dead1472 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨4,4,1,1⟩ none none none :=
  certified good1472 later1472 strict1472

theorem early1630 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 1046249228900000 := by
  have t := stage_sum front1472_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1472_1_0_any (front1472_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1472_2_0_any (front1472_2_1_any none) (front1472_2_2_any none) (front1472_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1630 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨3,4,1,2⟩ none none none :=
  strict_of early1630 (by decide +kernel)
theorem dead1630 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨3,4,1,2⟩ none none none :=
  certified good1472 later1472 strict1630

theorem early1902 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 1056287154980000 := by
  have t := stage_sum front1472_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1472_1_0_any (front1472_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1472_2_0_any (front1472_2_1_any none) (front1472_2_2_any none) (front1472_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1902 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨3,4,2,1⟩ none none none :=
  strict_of early1902 (by decide +kernel)
theorem dead1902 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨3,4,2,1⟩ none none none :=
  certified good1472 later1472 strict1902

theorem early3399 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ (some ⟨1,1,3,5⟩) (some ⟨2,2,3,3⟩) none ≤ 1065710077160000 := by
  have t := stage_sum front1472_0_0_3511 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front1472_1_0_1135 (front1472_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 (some ⟨2,2,3,3⟩)) front1472_2_0_2233 (front1472_2_1_any (some ⟨2,2,3,3⟩)) (front1472_2_2_any (some ⟨2,2,3,3⟩)) (front1472_2_3_any (some ⟨2,2,3,3⟩))) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3399 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨3,5,1,1⟩ (some ⟨1,1,3,5⟩) (some ⟨2,2,3,3⟩) none :=
  strict_of early3399 (by decide +kernel)
theorem dead3399 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨3,5,1,1⟩ (some ⟨1,1,3,5⟩) (some ⟨2,2,3,3⟩) none :=
  certified good1472 later1472 strict3399

theorem early6056 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 1045945680980000 := by
  have t := stage_sum front1472_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1472_1_0_any (front1472_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1472_2_0_any (front1472_2_1_any none) (front1472_2_2_any none) (front1472_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6056 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨2,4,2,2⟩ none none none :=
  strict_of early6056 (by decide +kernel)
theorem dead6056 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨2,4,2,2⟩ none none none :=
  certified good1472 later1472 strict6056

theorem early12731 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ (some ⟨1,1,5,3⟩) (some ⟨2,2,3,3⟩) none ≤ 1065706576520000 := by
  have t := stage_sum front1472_0_0_3511 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front1472_1_0_1153 (front1472_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 (some ⟨2,2,3,3⟩)) front1472_2_0_2233 (front1472_2_1_any (some ⟨2,2,3,3⟩)) (front1472_2_2_any (some ⟨2,2,3,3⟩)) (front1472_2_3_any (some ⟨2,2,3,3⟩))) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12731 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨3,5,1,1⟩ (some ⟨1,1,5,3⟩) (some ⟨2,2,3,3⟩) none :=
  strict_of early12731 (by decide +kernel)
theorem dead12731 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨3,5,1,1⟩ (some ⟨1,1,5,3⟩) (some ⟨2,2,3,3⟩) none :=
  certified good1472 later1472 strict12731

theorem early12992 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ (some ⟨1,1,4,4⟩) (some ⟨2,2,3,3⟩) none ≤ 1065708326840000 := by
  have t := stage_sum front1472_0_0_3511 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front1472_1_0_1144 (front1472_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 (some ⟨2,2,3,3⟩)) front1472_2_0_2233 (front1472_2_1_any (some ⟨2,2,3,3⟩)) (front1472_2_2_any (some ⟨2,2,3,3⟩)) (front1472_2_3_any (some ⟨2,2,3,3⟩))) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨98395,97922,74808,99000⟩ (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1472_3_0_any (front1472_3_1_any none) (front1472_3_2_any none) (front1472_3_3_any none) (front1472_3_4_any none) (front1472_3_5_any none) (front1472_3_6_any none) (front1472_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12992 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨98395,97922,74808,99000⟩ (four ⟨40,40,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 20946994500515957227586056250 ⟨3,5,1,1⟩ (some ⟨1,1,4,4⟩) (some ⟨2,2,3,3⟩) none :=
  strict_of early12992 (by decide +kernel)
theorem dead12992 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨3,5,1,1⟩ (some ⟨1,1,4,4⟩) (some ⟨2,2,3,3⟩) none :=
  certified good1472 later1472 strict12992

end NDCSGeneral.Q3.Eleven
