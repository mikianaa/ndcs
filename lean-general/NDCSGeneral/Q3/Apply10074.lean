import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes10074

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good10074 : good (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later10074 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨65296,80000,51205,49720⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 14241525844960721637450446875 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨65296,80000,51205,49720⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify10074_0) (ticket_bound (by decide) verify10074_1) (ticket_bound (by decide) verify10074_2) (ticket_bound (by decide) verify10074_3) (ticket_bound (by decide) verify10074_4) (ticket_bound (by decide) verify10074_5) (ticket_bound (by decide) verify10074_6) (ticket_bound (by decide) verify10074_7) (ticket_bound (by decide) verify10074_8) (ticket_bound (by decide) verify10074_9) (ticket_bound (by decide) verify10074_10) (ticket_bound (by decide) verify10074_11) (ticket_bound (by decide) verify10074_12) (ticket_bound (by decide) verify10074_13) (ticket_bound (by decide) verify10074_14) (ticket_bound (by decide) verify10074_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front10074_0_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 194808096600000 := by apply early_test; decide +kernel

theorem front10074_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 137095037235000 := by apply early_test; decide +kernel

theorem front10074_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 35905955085000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 35905955085000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 108893099735000 := by apply early_test; decide +kernel

theorem front10074_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 28613144465000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 28613144465000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 22818179705000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 22818179705000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 3891581775000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 3891581775000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 93557572187500 := by apply early_test; decide +kernel

theorem front10074_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 22999052332500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 22999052332500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 18291912432500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 18291912432500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3032931487500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3032931487500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 16949666567500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 16949666567500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 2804014912500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 2804014912500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 2239595972500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 2239595972500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front10074_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 285932587500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 285932587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early10074 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨65296,80000,51205,49720⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ none none none ≤ 692185773080000 := by
  have t := stage_sum front10074_0_0_1153 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front10074_1_0_any (front10074_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front10074_2_0_any (front10074_2_1_any none) (front10074_2_2_any none) (front10074_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ (weightAt ⟨65296,80000,51205,49720⟩ (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front10074_3_0_any (front10074_3_1_any none) (front10074_3_2_any none) (front10074_3_3_any none) (front10074_3_4_any none) (front10074_3_5_any none) (front10074_3_6_any none) (front10074_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10074 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨65296,80000,51205,49720⟩ (four ⟨20,20,50,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14241525844960721637450446875 ⟨1,1,5,3⟩ none none none :=
  strict_of early10074 (by decide +kernel)
theorem dead10074 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,3,1,2⟩ ⟨1,1,5,3⟩ none none none :=
  certified good10074 later10074 strict10074

end NDCSGeneral.Q3.Eleven
