import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9539

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9539 : good (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9539 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨124128,160000,95535,114642⟩ (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 28422771456529069801740637500 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨124128,160000,95535,114642⟩ (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9539_0) (ticket_bound (by decide) verify9539_1) (ticket_bound (by decide) verify9539_2) (ticket_bound (by decide) verify9539_3) (ticket_bound (by decide) verify9539_4) (ticket_bound (by decide) verify9539_5) (ticket_bound (by decide) verify9539_6) (ticket_bound (by decide) verify9539_7) (ticket_bound (by decide) verify9539_8) (ticket_bound (by decide) verify9539_9) (ticket_bound (by decide) verify9539_10) (ticket_bound (by decide) verify9539_11) (ticket_bound (by decide) verify9539_12) (ticket_bound (by decide) verify9539_13) (ticket_bound (by decide) verify9539_14) (ticket_bound (by decide) verify9539_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9539_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 393835763880000 := by apply early_test; decide +kernel

theorem front9539_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 268242618605000 := by apply early_test; decide +kernel

theorem front9539_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 76737912875000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 76737912875000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 210214724085000 := by apply early_test; decide +kernel

theorem front9539_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 61409158735000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 61409158735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 44254301655000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 44254301655000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 8229962225000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 8229962225000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 180589552092500 := by apply early_test; decide +kernel

theorem front9539_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 49273893187500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 49273893187500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 35538154887500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 35538154887500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 6410367152500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 6410367152500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 32934960672500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 32934960672500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 5926251727500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 5926251727500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 4397673267500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 4397673267500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9539_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 600982052500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 600982052500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early9539 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨124128,160000,95535,114642⟩ (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ none none none ≤ 1378596277100000 := by
  have t := stage_sum front9539_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9539_1_0_any (front9539_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9539_2_0_any (front9539_2_1_any none) (front9539_2_2_any none) (front9539_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨124128,160000,95535,114642⟩ (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9539_3_0_any (front9539_3_1_any none) (front9539_3_2_any none) (front9539_3_3_any none) (front9539_3_4_any none) (front9539_3_5_any none) (front9539_3_6_any none) (front9539_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9539 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨124128,160000,95535,114642⟩ (four ⟨20,20,34,50⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 28422771456529069801740637500 ⟨1,1,3,5⟩ none none none :=
  strict_of early9539 (by decide +kernel)
theorem dead9539 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,1,3,5⟩ none none none :=
  certified good9539 later9539 strict9539

end NDCSGeneral.Q3.Eleven
