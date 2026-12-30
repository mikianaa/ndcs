import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8245

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8245 : good (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8245 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 206768548652401566259677726250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8245_0) (ticket_bound (by decide) verify8245_1) (ticket_bound (by decide) verify8245_2) (ticket_bound (by decide) verify8245_3) (ticket_bound (by decide) verify8245_4) (ticket_bound (by decide) verify8245_5) (ticket_bound (by decide) verify8245_6) (ticket_bound (by decide) verify8245_7) (ticket_bound (by decide) verify8245_8) (ticket_bound (by decide) verify8245_9) (ticket_bound (by decide) verify8245_10) (ticket_bound (by decide) verify8245_11) (ticket_bound (by decide) verify8245_12) (ticket_bound (by decide) verify8245_13) (ticket_bound (by decide) verify8245_14) (ticket_bound (by decide) verify8245_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8245_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 3275114901240000 := by apply early_test; decide +kernel

theorem front8245_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 2062760656125000 := by apply early_test; decide +kernel

theorem front8245_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 476572210140000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 476572210140000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1650212945325000 := by apply early_test; decide +kernel

theorem front8245_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 380803226175000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 380803226175000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 327809162555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 327809162555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 51713524935000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 51713524935000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1399464732502500 := by apply early_test; decide +kernel

theorem front8245_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 302068581307500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 302068581307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 263672405987500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 263672405987500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 40289221172500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 40289221172500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 244389514072500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 244389514072500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 37247249117500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 37247249117500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 32277703007500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 32277703007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3785556512500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3785556512500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8245_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 3265392404040000 := by apply early_test; decide +kernel

theorem front8245_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 3208954847280000 := by apply early_test; decide +kernel

theorem early8245 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 10548181590175000 := by
  have t := stage_sum front8245_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8245_1_0_any (front8245_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8245_2_0_any (front8245_2_1_any none) (front8245_2_2_any none) (front8245_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8245_3_0_any (front8245_3_1_any none) (front8245_3_2_any none) (front8245_3_3_any none) (front8245_3_4_any none) (front8245_3_5_any none) (front8245_3_6_any none) (front8245_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8245 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 206768548652401566259677726250 ⟨2,3,2,3⟩ none none none :=
  strict_of early8245 (by decide +kernel)
theorem dead8245 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨2,3,2,3⟩ none none none :=
  certified good8245 later8245 strict8245

theorem early8607 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 10538459092975000 := by
  have t := stage_sum front8245_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8245_1_0_any (front8245_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8245_2_0_any (front8245_2_1_any none) (front8245_2_2_any none) (front8245_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8245_3_0_any (front8245_3_1_any none) (front8245_3_2_any none) (front8245_3_3_any none) (front8245_3_4_any none) (front8245_3_5_any none) (front8245_3_6_any none) (front8245_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8607 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 206768548652401566259677726250 ⟨3,3,1,3⟩ none none none :=
  strict_of early8607 (by decide +kernel)
theorem dead8607 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨3,3,1,3⟩ none none none :=
  certified good8245 later8245 strict8607

theorem early10661 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 10482021536215000 := by
  have t := stage_sum front8245_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8245_1_0_any (front8245_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8245_2_0_any (front8245_2_1_any none) (front8245_2_2_any none) (front8245_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨925430,903771,740070,990000⟩ (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8245_3_0_any (front8245_3_1_any none) (front8245_3_2_any none) (front8245_3_3_any none) (front8245_3_4_any none) (front8245_3_5_any none) (front8245_3_6_any none) (front8245_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10661 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨925430,903771,740070,990000⟩ (four ⟨40,30,20,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 206768548652401566259677726250 ⟨3,2,2,3⟩ none none none :=
  strict_of early10661 (by decide +kernel)
theorem dead10661 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨3,2,2,3⟩ none none none :=
  certified good8245 later8245 strict10661

end NDCSGeneral.Q3.Eleven
