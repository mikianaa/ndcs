import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes3086

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good3086 : good (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later3086 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 399371146355815874594285591250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify3086_0) (ticket_bound (by decide) verify3086_1) (ticket_bound (by decide) verify3086_2) (ticket_bound (by decide) verify3086_3) (ticket_bound (by decide) verify3086_4) (ticket_bound (by decide) verify3086_5) (ticket_bound (by decide) verify3086_6) (ticket_bound (by decide) verify3086_7) (ticket_bound (by decide) verify3086_8) (ticket_bound (by decide) verify3086_9) (ticket_bound (by decide) verify3086_10) (ticket_bound (by decide) verify3086_11) (ticket_bound (by decide) verify3086_12) (ticket_bound (by decide) verify3086_13) (ticket_bound (by decide) verify3086_14) (ticket_bound (by decide) verify3086_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front3086_0_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,5,1,1⟩) [] [] ≤ 6513591520800000 := by apply early_test; decide +kernel

theorem front3086_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 3897233891395000 := by apply early_test; decide +kernel

theorem front3086_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 929292471510000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 929292471510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 3088256996080000 := by apply early_test; decide +kernel

theorem front3086_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 761545849645000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 761545849645000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 626228635860000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 626228635860000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 100638691340000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 100638691340000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 2637351031417500 := by apply early_test; decide +kernel

theorem front3086_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 605696370822500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 605696370822500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 504052689187500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 504052689187500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 78422971107500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 78422971107500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 467215710607500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 467215710607500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 72503048087500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 72503048087500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 62008946227500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 62008946227500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 7383894867500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 7383894867500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3086_0_0_5311 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 6048914816880000 := by apply early_test; decide +kernel

theorem early3086 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,5,1,1⟩ none none none ≤ 20351422718955000 := by
  have t := stage_sum front3086_0_0_3511 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3086_1_0_any (front3086_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3086_2_0_any (front3086_2_1_any none) (front3086_2_2_any none) (front3086_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3086_3_0_any (front3086_3_1_any none) (front3086_3_2_any none) (front3086_3_3_any none) (front3086_3_4_any none) (front3086_3_5_any none) (front3086_3_6_any none) (front3086_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3086 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 399371146355815874594285591250 ⟨3,5,1,1⟩ none none none :=
  strict_of early3086 (by decide +kernel)
theorem dead3086 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ none none none :=
  certified good3086 later3086 strict3086

theorem early11945 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 19886746015035000 := by
  have t := stage_sum front3086_0_0_5311 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3086_1_0_any (front3086_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3086_2_0_any (front3086_2_1_any none) (front3086_2_2_any none) (front3086_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨2113837,2065360,1389932,1720000⟩ (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3086_3_0_any (front3086_3_1_any none) (front3086_3_2_any none) (front3086_3_3_any none) (front3086_3_4_any none) (front3086_3_5_any none) (front3086_3_6_any none) (front3086_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11945 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2113837,2065360,1389932,1720000⟩ (four ⟨50,44,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 399371146355815874594285591250 ⟨5,3,1,1⟩ none none none :=
  strict_of early11945 (by decide +kernel)
theorem dead11945 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨5,3,1,1⟩ none none none :=
  certified good3086 later3086 strict11945

end NDCSGeneral.Q3.Eleven
