import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7068

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7068 : good (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7068 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 4519069704952883627329681250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7068_0) (ticket_bound (by decide) verify7068_1) (ticket_bound (by decide) verify7068_2) (ticket_bound (by decide) verify7068_3) (ticket_bound (by decide) verify7068_4) (ticket_bound (by decide) verify7068_5) (ticket_bound (by decide) verify7068_6) (ticket_bound (by decide) verify7068_7) (ticket_bound (by decide) verify7068_8) (ticket_bound (by decide) verify7068_9) (ticket_bound (by decide) verify7068_10) (ticket_bound (by decide) verify7068_11) (ticket_bound (by decide) verify7068_12) (ticket_bound (by decide) verify7068_13) (ticket_bound (by decide) verify7068_14) (ticket_bound (by decide) verify7068_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7068_0_0_3322 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,2,2⟩) [] [] ≤ 70239652080000 := by apply early_test; decide +kernel

theorem front7068_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 45146221445000 := by apply early_test; decide +kernel

theorem front7068_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 10213265270000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 10213265270000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 36360430620000 := by apply early_test; decide +kernel

theorem front7068_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 8340589810000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 8340589810000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 7146355705000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 7146355705000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 1105568905000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 1105568905000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 30575985565000 := by apply early_test; decide +kernel

theorem front7068_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 6615788605000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 6615788605000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 5748301860000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 5748301860000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 861315145000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 861315145000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 5327927995000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 5327927995000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 796281680000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 796281680000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 703815480000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 703815480000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 80913565000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 80913565000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7068_0_0_5311 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 70086393000000 := by apply early_test; decide +kernel

theorem front7068_0_0_4312 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,1,2⟩) [] [] ≤ 70032424800000 := by apply early_test; decide +kernel

theorem front7068_0_0_4321 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨4,3,2,1⟩) [] [] ≤ 69758314080000 := by apply early_test; decide +kernel

theorem early7068 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,2,2⟩ none none none ≤ 229262413730000 := by
  have t := stage_sum front7068_0_0_3322 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7068_1_0_any (front7068_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7068_2_0_any (front7068_2_1_any none) (front7068_2_2_any none) (front7068_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7068_3_0_any (front7068_3_1_any none) (front7068_3_2_any none) (front7068_3_3_any none) (front7068_3_4_any none) (front7068_3_5_any none) (front7068_3_6_any none) (front7068_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7068 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4519069704952883627329681250 ⟨3,3,2,2⟩ none none none :=
  strict_of early7068 (by decide +kernel)
theorem dead7068 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨3,3,2,2⟩ none none none :=
  certified good7068 later7068 strict7068

theorem early7369 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 229109154650000 := by
  have t := stage_sum front7068_0_0_5311 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7068_1_0_any (front7068_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7068_2_0_any (front7068_2_1_any none) (front7068_2_2_any none) (front7068_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7068_3_0_any (front7068_3_1_any none) (front7068_3_2_any none) (front7068_3_3_any none) (front7068_3_4_any none) (front7068_3_5_any none) (front7068_3_6_any none) (front7068_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7369 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4519069704952883627329681250 ⟨5,3,1,1⟩ none none none :=
  strict_of early7369 (by decide +kernel)
theorem dead7369 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨5,3,1,1⟩ none none none :=
  certified good7068 later7068 strict7369

theorem early7474 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,1,2⟩ none none none ≤ 229055186450000 := by
  have t := stage_sum front7068_0_0_4312 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7068_1_0_any (front7068_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7068_2_0_any (front7068_2_1_any none) (front7068_2_2_any none) (front7068_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7068_3_0_any (front7068_3_1_any none) (front7068_3_2_any none) (front7068_3_3_any none) (front7068_3_4_any none) (front7068_3_5_any none) (front7068_3_6_any none) (front7068_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7474 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4519069704952883627329681250 ⟨4,3,1,2⟩ none none none :=
  strict_of early7474 (by decide +kernel)
theorem dead7474 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨4,3,1,2⟩ none none none :=
  certified good7068 later7068 strict7474

theorem early7909 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨4,3,2,1⟩ none none none ≤ 228781075730000 := by
  have t := stage_sum front7068_0_0_4321 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7068_1_0_any (front7068_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7068_2_0_any (front7068_2_1_any none) (front7068_2_2_any none) (front7068_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ (weightAt ⟨20185,20174,16128,20000⟩ (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7068_3_0_any (front7068_3_1_any none) (front7068_3_2_any none) (front7068_3_3_any none) (front7068_3_4_any none) (front7068_3_5_any none) (front7068_3_6_any none) (front7068_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7909 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨20185,20174,16128,20000⟩ (four ⟨50,30,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 4519069704952883627329681250 ⟨4,3,2,1⟩ none none none :=
  strict_of early7909 (by decide +kernel)
theorem dead7909 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,1,2⟩ ⟨4,3,2,1⟩ none none none :=
  certified good7068 later7068 strict7909

end NDCSGeneral.Q3.Eleven
