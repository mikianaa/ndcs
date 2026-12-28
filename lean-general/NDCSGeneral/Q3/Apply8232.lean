import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8232

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8232 : good (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8232 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 31431973277407314905757515000 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8232_0) (ticket_bound (by decide) verify8232_1) (ticket_bound (by decide) verify8232_2) (ticket_bound (by decide) verify8232_3) (ticket_bound (by decide) verify8232_4) (ticket_bound (by decide) verify8232_5) (ticket_bound (by decide) verify8232_6) (ticket_bound (by decide) verify8232_7) (ticket_bound (by decide) verify8232_8) (ticket_bound (by decide) verify8232_9) (ticket_bound (by decide) verify8232_10) (ticket_bound (by decide) verify8232_11) (ticket_bound (by decide) verify8232_12) (ticket_bound (by decide) verify8232_13) (ticket_bound (by decide) verify8232_14) (ticket_bound (by decide) verify8232_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8232_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 440302384080000 := by apply early_test; decide +kernel

theorem front8232_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 314821813995000 := by apply early_test; decide +kernel

theorem front8232_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 76324734590000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 76324734590000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 250147226495000 := by apply early_test; decide +kernel

theorem front8232_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 59768272155000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 59768272155000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 48888540075000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 48888540075000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 8304454695000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 8304454695000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 210032525567500 := by apply early_test; decide +kernel

theorem front8232_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 48171070852500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 48171070852500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 39322583872500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 39322583872500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 6470199607500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 6470199607500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 36446787397500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 36446787397500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 5981702272500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 5981702272500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 4813026172500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 4813026172500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 608231587500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 608231587500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8232_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 440298406080000 := by apply early_test; decide +kernel

theorem front8232_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 435851638560000 := by apply early_test; decide +kernel

theorem early8232 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 1550403553415000 := by
  have t := stage_sum front8232_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8232_1_0_any (front8232_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8232_2_0_any (front8232_2_1_any none) (front8232_2_2_any none) (front8232_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8232_3_0_any (front8232_3_1_any none) (front8232_3_2_any none) (front8232_3_3_any none) (front8232_3_4_any none) (front8232_3_5_any none) (front8232_3_6_any none) (front8232_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8232 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 31431973277407314905757515000 ⟨1,2,3,4⟩ none none none :=
  strict_of early8232 (by decide +kernel)
theorem dead8232 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨1,2,3,4⟩ none none none :=
  certified good8232 later8232 strict8232

theorem early8235 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 1550399575415000 := by
  have t := stage_sum front8232_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8232_1_0_any (front8232_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8232_2_0_any (front8232_2_1_any none) (front8232_2_2_any none) (front8232_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8232_3_0_any (front8232_3_1_any none) (front8232_3_2_any none) (front8232_3_3_any none) (front8232_3_4_any none) (front8232_3_5_any none) (front8232_3_6_any none) (front8232_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8235 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 31431973277407314905757515000 ⟨2,1,3,4⟩ none none none :=
  strict_of early8235 (by decide +kernel)
theorem dead8235 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2,1,3,4⟩ none none none :=
  certified good8232 later8232 strict8235

theorem early9298 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 1545952807895000 := by
  have t := stage_sum front8232_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front8232_1_0_any (front8232_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8232_2_0_any (front8232_2_1_any none) (front8232_2_2_any none) (front8232_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨141495,141510,121752,160000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8232_3_0_any (front8232_3_1_any none) (front8232_3_2_any none) (front8232_3_3_any none) (front8232_3_4_any none) (front8232_3_5_any none) (front8232_3_6_any none) (front8232_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9298 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨141495,141510,121752,160000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 31431973277407314905757515000 ⟨2,2,2,4⟩ none none none :=
  strict_of early9298 (by decide +kernel)
theorem dead9298 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2,2,2,4⟩ none none none :=
  certified good8232 later8232 strict9298

end NDCSGeneral.Q3.Eleven
