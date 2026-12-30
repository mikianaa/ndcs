import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8312

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8312 : good (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8312 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 45495754570213377880134471250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8312_0) (ticket_bound (by decide) verify8312_1) (ticket_bound (by decide) verify8312_2) (ticket_bound (by decide) verify8312_3) (ticket_bound (by decide) verify8312_4) (ticket_bound (by decide) verify8312_5) (ticket_bound (by decide) verify8312_6) (ticket_bound (by decide) verify8312_7) (ticket_bound (by decide) verify8312_8) (ticket_bound (by decide) verify8312_9) (ticket_bound (by decide) verify8312_10) (ticket_bound (by decide) verify8312_11) (ticket_bound (by decide) verify8312_12) (ticket_bound (by decide) verify8312_13) (ticket_bound (by decide) verify8312_14) (ticket_bound (by decide) verify8312_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8312_0_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,2,2⟩) [] [] ≤ 705626709840000 := by apply early_test; decide +kernel

theorem front8312_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 454033824595000 := by apply early_test; decide +kernel

theorem front8312_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 102980614230000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 102980614230000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 365638022575000 := by apply early_test; decide +kernel

theorem front8312_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 83781398265000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 83781398265000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 71968071915000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 71968071915000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 11171053175000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 11171053175000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 307808415907500 := by apply early_test; decide +kernel

theorem front8312_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 66423083232500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 66423083232500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 57914123512500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 57914123512500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 8703175847500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 8703175847500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 53680707517500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 53680707517500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 8046055072500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 8046055072500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 7113131572500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 7113131572500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 817726547500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 817726547500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8312_0_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 704090804040000 := by apply early_test; decide +kernel

theorem front8312_0_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,1,2⟩) [] [] ≤ 703278363840000 := by apply early_test; decide +kernel

theorem front8312_0_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,2,1⟩) [] [] ≤ 701061291840000 := by apply early_test; decide +kernel

theorem early8312 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,2,2⟩ none none none ≤ 2305706113805000 := by
  have t := stage_sum front8312_0_0_3322 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8312_1_0_any (front8312_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8312_2_0_any (front8312_2_1_any none) (front8312_2_2_any none) (front8312_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8312_3_0_any (front8312_3_1_any none) (front8312_3_2_any none) (front8312_3_3_any none) (front8312_3_4_any none) (front8312_3_5_any none) (front8312_3_6_any none) (front8312_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8312 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 45495754570213377880134471250 ⟨3,3,2,2⟩ none none none :=
  strict_of early8312 (by decide +kernel)
theorem dead8312 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,3,2,2⟩ none none none :=
  certified good8312 later8312 strict8312

theorem early8564 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 2304170208005000 := by
  have t := stage_sum front8312_0_0_5311 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8312_1_0_any (front8312_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8312_2_0_any (front8312_2_1_any none) (front8312_2_2_any none) (front8312_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8312_3_0_any (front8312_3_1_any none) (front8312_3_2_any none) (front8312_3_3_any none) (front8312_3_4_any none) (front8312_3_5_any none) (front8312_3_6_any none) (front8312_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8564 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 45495754570213377880134471250 ⟨5,3,1,1⟩ none none none :=
  strict_of early8564 (by decide +kernel)
theorem dead8564 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨5,3,1,1⟩ none none none :=
  certified good8312 later8312 strict8564

theorem early8702 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,1,2⟩ none none none ≤ 2303357767805000 := by
  have t := stage_sum front8312_0_0_4312 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8312_1_0_any (front8312_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8312_2_0_any (front8312_2_1_any none) (front8312_2_2_any none) (front8312_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8312_3_0_any (front8312_3_1_any none) (front8312_3_2_any none) (front8312_3_3_any none) (front8312_3_4_any none) (front8312_3_5_any none) (front8312_3_6_any none) (front8312_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8702 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 45495754570213377880134471250 ⟨4,3,1,2⟩ none none none :=
  strict_of early8702 (by decide +kernel)
theorem dead8702 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨4,3,1,2⟩ none none none :=
  certified good8312 later8312 strict8702

theorem early9054 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,2,1⟩ none none none ≤ 2301140695805000 := by
  have t := stage_sum front8312_0_0_4321 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8312_1_0_any (front8312_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8312_2_0_any (front8312_2_1_any none) (front8312_2_2_any none) (front8312_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨202785,202928,162800,200000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8312_3_0_any (front8312_3_1_any none) (front8312_3_2_any none) (front8312_3_3_any none) (front8312_3_4_any none) (front8312_3_5_any none) (front8312_3_6_any none) (front8312_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9054 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨202785,202928,162800,200000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 45495754570213377880134471250 ⟨4,3,2,1⟩ none none none :=
  strict_of early9054 (by decide +kernel)
theorem dead9054 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨4,3,2,1⟩ none none none :=
  certified good8312 later8312 strict9054

end NDCSGeneral.Q3.Eleven
