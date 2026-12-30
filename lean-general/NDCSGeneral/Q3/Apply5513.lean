import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5513

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5513 : good (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5513 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 90167923387931973976290512500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5513_0) (ticket_bound (by decide) verify5513_1) (ticket_bound (by decide) verify5513_2) (ticket_bound (by decide) verify5513_3) (ticket_bound (by decide) verify5513_4) (ticket_bound (by decide) verify5513_5) (ticket_bound (by decide) verify5513_6) (ticket_bound (by decide) verify5513_7) (ticket_bound (by decide) verify5513_8) (ticket_bound (by decide) verify5513_9) (ticket_bound (by decide) verify5513_10) (ticket_bound (by decide) verify5513_11) (ticket_bound (by decide) verify5513_12) (ticket_bound (by decide) verify5513_13) (ticket_bound (by decide) verify5513_14) (ticket_bound (by decide) verify5513_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5513_0_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,2,2⟩) [] [] ≤ 1402630494720000 := by apply early_test; decide +kernel

theorem front5513_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 900477151145000 := by apply early_test; decide +kernel

theorem front5513_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 203609481270000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 203609481270000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 725488266375000 := by apply early_test; decide +kernel

theorem front5513_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 166545564725000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 166545564725000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 142689335865000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 142689335865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 21987168705000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 21987168705000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 610996485057500 := by apply early_test; decide +kernel

theorem front5513_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 132170924222500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 132170924222500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 114717541512500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 114717541512500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 17128982617500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 17128982617500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 106324051167500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 106324051167500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 15835619752500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 15835619752500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 13995657372500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 13995657372500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1608628237500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1608628237500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5513_0_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 1399066074120000 := by apply early_test; decide +kernel

theorem front5513_0_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,1,2⟩) [] [] ≤ 1398291557520000 := by apply early_test; decide +kernel

theorem front5513_0_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,2,1⟩) [] [] ≤ 1392726600720000 := by apply early_test; decide +kernel

theorem front5513_0_0_4222 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,2,2,2⟩) [] [] ≤ 1370659733040000 := by apply early_test; decide +kernel

theorem early5513 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,2,2⟩ none none none ≤ 4576205352745000 := by
  have t := stage_sum front5513_0_0_3322 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5513_1_0_any (front5513_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5513_2_0_any (front5513_2_1_any none) (front5513_2_2_any none) (front5513_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5513_3_0_any (front5513_3_1_any none) (front5513_3_2_any none) (front5513_3_3_any none) (front5513_3_4_any none) (front5513_3_5_any none) (front5513_3_6_any none) (front5513_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5513 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 90167923387931973976290512500 ⟨3,3,2,2⟩ none none none :=
  strict_of early5513 (by decide +kernel)
theorem dead5513 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨3,3,2,2⟩ none none none :=
  certified good5513 later5513 strict5513

theorem early5832 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 4572640932145000 := by
  have t := stage_sum front5513_0_0_5311 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5513_1_0_any (front5513_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5513_2_0_any (front5513_2_1_any none) (front5513_2_2_any none) (front5513_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5513_3_0_any (front5513_3_1_any none) (front5513_3_2_any none) (front5513_3_3_any none) (front5513_3_4_any none) (front5513_3_5_any none) (front5513_3_6_any none) (front5513_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5832 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 90167923387931973976290512500 ⟨5,3,1,1⟩ none none none :=
  strict_of early5832 (by decide +kernel)
theorem dead5832 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨5,3,1,1⟩ none none none :=
  certified good5513 later5513 strict5832

theorem early5897 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,1,2⟩ none none none ≤ 4571866415545000 := by
  have t := stage_sum front5513_0_0_4312 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5513_1_0_any (front5513_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5513_2_0_any (front5513_2_1_any none) (front5513_2_2_any none) (front5513_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5513_3_0_any (front5513_3_1_any none) (front5513_3_2_any none) (front5513_3_3_any none) (front5513_3_4_any none) (front5513_3_5_any none) (front5513_3_6_any none) (front5513_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5897 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 90167923387931973976290512500 ⟨4,3,1,2⟩ none none none :=
  strict_of early5897 (by decide +kernel)
theorem dead5897 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨4,3,1,2⟩ none none none :=
  certified good5513 later5513 strict5897

theorem early6405 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,2,1⟩ none none none ≤ 4566301458745000 := by
  have t := stage_sum front5513_0_0_4321 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5513_1_0_any (front5513_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5513_2_0_any (front5513_2_1_any none) (front5513_2_2_any none) (front5513_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5513_3_0_any (front5513_3_1_any none) (front5513_3_2_any none) (front5513_3_3_any none) (front5513_3_4_any none) (front5513_3_5_any none) (front5513_3_6_any none) (front5513_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6405 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 90167923387931973976290512500 ⟨4,3,2,1⟩ none none none :=
  strict_of early6405 (by decide +kernel)
theorem dead6405 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨4,3,2,1⟩ none none none :=
  certified good5513 later5513 strict6405

theorem early8381 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,2,2,2⟩ none none none ≤ 4544234591065000 := by
  have t := stage_sum front5513_0_0_4222 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5513_1_0_any (front5513_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5513_2_0_any (front5513_2_1_any none) (front5513_2_2_any none) (front5513_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨402655,402468,322320,400000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5513_3_0_any (front5513_3_1_any none) (front5513_3_2_any none) (front5513_3_3_any none) (front5513_3_4_any none) (front5513_3_5_any none) (front5513_3_6_any none) (front5513_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8381 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨402655,402468,322320,400000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 90167923387931973976290512500 ⟨4,2,2,2⟩ none none none :=
  strict_of early8381 (by decide +kernel)
theorem dead8381 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨4,2,2,2⟩ none none none :=
  certified good5513 later5513 strict8381

end NDCSGeneral.Q3.Eleven
