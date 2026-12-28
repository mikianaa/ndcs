import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes13825

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good13825 : good (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later13825 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3347980,3267660,3226311,3366000⟩ (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 721227139648126651015151379375 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3347980,3267660,3226311,3366000⟩ (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify13825_0) (ticket_bound (by decide) verify13825_1) (ticket_bound (by decide) verify13825_2) (ticket_bound (by decide) verify13825_3) (ticket_bound (by decide) verify13825_4) (ticket_bound (by decide) verify13825_5) (ticket_bound (by decide) verify13825_6) (ticket_bound (by decide) verify13825_7) (ticket_bound (by decide) verify13825_8) (ticket_bound (by decide) verify13825_9) (ticket_bound (by decide) verify13825_10) (ticket_bound (by decide) verify13825_11) (ticket_bound (by decide) verify13825_12) (ticket_bound (by decide) verify13825_13) (ticket_bound (by decide) verify13825_14) (ticket_bound (by decide) verify13825_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front13825_0_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 10135519759560000 := by apply early_test; decide +kernel

theorem front13825_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 7239696794525000 := by apply early_test; decide +kernel

theorem front13825_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1876373315895000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1876373315895000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 5605387127775000 := by apply early_test; decide +kernel

theorem front13825_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1476425257775000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1476425257775000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1112324234015000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1112324234015000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 202513580605000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 202513580605000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 4686254897192500 := by apply early_test; decide +kernel

theorem front13825_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1187981102307500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1187981102307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 894852403287500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 894852403287500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 157711130972500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 157711130972500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 829421565992500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 829421565992500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 145798567407500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 145798567407500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 109682355747500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 109682355747500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front13825_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 14760368192500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 14760368192500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early13825 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3347980,3267660,3226311,3366000⟩ (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ none none none ≤ 35674702461250000 := by
  have t := stage_sum front13825_0_0_1153 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front13825_1_0_any (front13825_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front13825_2_0_any (front13825_2_1_any none) (front13825_2_2_any none) (front13825_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ (weightAt ⟨3347980,3267660,3226311,3366000⟩ (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front13825_3_0_any (front13825_3_1_any none) (front13825_3_2_any none) (front13825_3_3_any none) (front13825_3_4_any none) (front13825_3_5_any none) (front13825_3_6_any none) (front13825_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13825 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨3347980,3267660,3226311,3366000⟩ (four ⟨31,28,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 721227139648126651015151379375 ⟨1,1,5,3⟩ none none none :=
  strict_of early13825 (by decide +kernel)
theorem dead13825 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨4,4,1,1⟩ ⟨1,1,5,3⟩ none none none :=
  certified good13825 later13825 strict13825

end NDCSGeneral.Q3.Eleven
