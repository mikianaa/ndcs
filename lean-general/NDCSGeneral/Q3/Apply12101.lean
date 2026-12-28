import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes12101

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good12101 : good (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later12101 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨211761,209000,145548,180000⟩ (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 41420877811387743316091971875 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨211761,209000,145548,180000⟩ (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify12101_0) (ticket_bound (by decide) verify12101_1) (ticket_bound (by decide) verify12101_2) (ticket_bound (by decide) verify12101_3) (ticket_bound (by decide) verify12101_4) (ticket_bound (by decide) verify12101_5) (ticket_bound (by decide) verify12101_6) (ticket_bound (by decide) verify12101_7) (ticket_bound (by decide) verify12101_8) (ticket_bound (by decide) verify12101_9) (ticket_bound (by decide) verify12101_10) (ticket_bound (by decide) verify12101_11) (ticket_bound (by decide) verify12101_12) (ticket_bound (by decide) verify12101_13) (ticket_bound (by decide) verify12101_14) (ticket_bound (by decide) verify12101_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front12101_0_0_5311 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨5,3,1,1⟩) [] [] ≤ 636899281200000 := by apply early_test; decide +kernel

theorem front12101_1_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 407033255135000 := by apply early_test; decide +kernel

theorem front12101_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 95924800270000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 95924800270000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 323217946800000 := by apply early_test; decide +kernel

theorem front12101_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 76956290625000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 76956290625000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 65416137700000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 65416137700000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 10368982380000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 10368982380000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 275956397967500 := by apply early_test; decide +kernel

theorem front12101_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 61252160992500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 61252160992500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 52623241217500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 52623241217500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 8079552017500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 8079552017500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 48775233117500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 48775233117500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 7469611877500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 7469611877500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 6447144017500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 6447144017500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front12101_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 760270337500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 760270337500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early12101 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨211761,209000,145548,180000⟩ (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨5,3,1,1⟩ none none none ≤ 2077180305655000 := by
  have t := stage_sum front12101_0_0_5311 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front12101_1_0_any (front12101_1_1_any none)) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front12101_2_0_any (front12101_2_1_any none) (front12101_2_2_any none) (front12101_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ (weightAt ⟨211761,209000,145548,180000⟩ (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front12101_3_0_any (front12101_3_1_any none) (front12101_3_2_any none) (front12101_3_3_any none) (front12101_3_4_any none) (front12101_3_5_any none) (front12101_3_6_any none) (front12101_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12101 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨211761,209000,145548,180000⟩ (four ⟨50,40,20,20⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 41420877811387743316091971875 ⟨5,3,1,1⟩ none none none :=
  strict_of early12101 (by decide +kernel)
theorem dead12101 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,1,2⟩ ⟨5,3,1,1⟩ none none none :=
  certified good12101 later12101 strict12101

end NDCSGeneral.Q3.Eleven
