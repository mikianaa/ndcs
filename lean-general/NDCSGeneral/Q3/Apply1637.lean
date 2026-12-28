import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1637

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1637 : good (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1637 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 131832362306508443676211058125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1637_0) (ticket_bound (by decide) verify1637_1) (ticket_bound (by decide) verify1637_2) (ticket_bound (by decide) verify1637_3) (ticket_bound (by decide) verify1637_4) (ticket_bound (by decide) verify1637_5) (ticket_bound (by decide) verify1637_6) (ticket_bound (by decide) verify1637_7) (ticket_bound (by decide) verify1637_8) (ticket_bound (by decide) verify1637_9) (ticket_bound (by decide) verify1637_10) (ticket_bound (by decide) verify1637_11) (ticket_bound (by decide) verify1637_12) (ticket_bound (by decide) verify1637_13) (ticket_bound (by decide) verify1637_14) (ticket_bound (by decide) verify1637_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1637_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 1843007930400000 := by apply early_test; decide +kernel

theorem front1637_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 1300523021655000 := by apply early_test; decide +kernel

theorem front1637_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 317530256290000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 317530256290000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1031382337590000 := by apply early_test; decide +kernel

theorem front1637_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 259985374440000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 259985374440000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 203265211635000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 203265211635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 34261936595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 34261936595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 876373734330000 := by apply early_test; decide +kernel

theorem front1637_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 206424368520000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 206424368520000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 163421073375000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 163421073375000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 26691844870000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 26691844870000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 151464296220000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 151464296220000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 24676436835000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 24676436835000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 19939747515000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 19939747515000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 2506948450000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 2506948450000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1637_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 1838304502320000 := by apply early_test; decide +kernel

theorem front1637_0_0_3421 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,2,1⟩) [] [] ≤ 1818094989360000 := by apply early_test; decide +kernel

theorem front1637_0_0_2422 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,4,2,2⟩) [] [] ≤ 1744243419360000 := by apply early_test; decide +kernel

theorem early1637 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 6461454518720000 := by
  have t := stage_sum front1637_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1637_1_0_any (front1637_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1637_2_0_any (front1637_2_1_any none) (front1637_2_2_any none) (front1637_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1637_3_0_any (front1637_3_1_any none) (front1637_3_2_any none) (front1637_3_3_any none) (front1637_3_4_any none) (front1637_3_5_any none) (front1637_3_6_any none) (front1637_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1637 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 131832362306508443676211058125 ⟨1,3,3,3⟩ none none none :=
  strict_of early1637 (by decide +kernel)
theorem dead1637 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨1,3,3,3⟩ none none none :=
  certified good1637 later1637 strict1637

theorem early1908 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 6456751090640000 := by
  have t := stage_sum front1637_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1637_1_0_any (front1637_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1637_2_0_any (front1637_2_1_any none) (front1637_2_2_any none) (front1637_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1637_3_0_any (front1637_3_1_any none) (front1637_3_2_any none) (front1637_3_3_any none) (front1637_3_4_any none) (front1637_3_5_any none) (front1637_3_6_any none) (front1637_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1908 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 131832362306508443676211058125 ⟨3,4,1,2⟩ none none none :=
  strict_of early1908 (by decide +kernel)
theorem dead1908 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3,4,1,2⟩ none none none :=
  certified good1637 later1637 strict1908

theorem early3050 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,2,1⟩ none none none ≤ 6436541577680000 := by
  have t := stage_sum front1637_0_0_3421 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1637_1_0_any (front1637_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1637_2_0_any (front1637_2_1_any none) (front1637_2_2_any none) (front1637_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1637_3_0_any (front1637_3_1_any none) (front1637_3_2_any none) (front1637_3_3_any none) (front1637_3_4_any none) (front1637_3_5_any none) (front1637_3_6_any none) (front1637_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3050 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 131832362306508443676211058125 ⟨3,4,2,1⟩ none none none :=
  strict_of early3050 (by decide +kernel)
theorem dead3050 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨3,4,2,1⟩ none none none :=
  certified good1637 later1637 strict3050

theorem early7437 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,4,2,2⟩ none none none ≤ 6362690007680000 := by
  have t := stage_sum front1637_0_0_2422 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1637_1_0_any (front1637_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1637_2_0_any (front1637_2_1_any none) (front1637_2_2_any none) (front1637_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ (weightAt ⟨656475,612290,502992,630000⟩ (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1637_3_0_any (front1637_3_1_any none) (front1637_3_2_any none) (front1637_3_3_any none) (front1637_3_4_any none) (front1637_3_5_any none) (front1637_3_6_any none) (front1637_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7437 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨656475,612290,502992,630000⟩ (four ⟨46,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 131832362306508443676211058125 ⟨2,4,2,2⟩ none none none :=
  strict_of early7437 (by decide +kernel)
theorem dead7437 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,3,2,3⟩ ⟨2,4,2,2⟩ none none none :=
  certified good1637 later1637 strict7437

end NDCSGeneral.Q3.Eleven
