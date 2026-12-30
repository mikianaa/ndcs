import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7974

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7974 : good (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7974 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 30127565451531496486094947500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7974_0) (ticket_bound (by decide) verify7974_1) (ticket_bound (by decide) verify7974_2) (ticket_bound (by decide) verify7974_3) (ticket_bound (by decide) verify7974_4) (ticket_bound (by decide) verify7974_5) (ticket_bound (by decide) verify7974_6) (ticket_bound (by decide) verify7974_7) (ticket_bound (by decide) verify7974_8) (ticket_bound (by decide) verify7974_9) (ticket_bound (by decide) verify7974_10) (ticket_bound (by decide) verify7974_11) (ticket_bound (by decide) verify7974_12) (ticket_bound (by decide) verify7974_13) (ticket_bound (by decide) verify7974_14) (ticket_bound (by decide) verify7974_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7974_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 418797342600000 := by apply early_test; decide +kernel

theorem front7974_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 301713379110000 := by apply early_test; decide +kernel

theorem front7974_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 74499051380000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 74499051380000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 240122007490000 := by apply early_test; decide +kernel

theorem front7974_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 58588191060000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 58588191060000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 46421957460000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 46421957460000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 8049167140000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 8049167140000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 201842526315000 := by apply early_test; decide +kernel

theorem front7974_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 47152594755000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 47152594755000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 37338764115000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 37338764115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 6269705015000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 6269705015000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 34608060735000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 34608060735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 5796224595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 5796224595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 4570323555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 4570323555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 587939975000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 587939975000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7974_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 418769655720000 := by apply early_test; decide +kernel

theorem front7974_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 417882216960000 := by apply early_test; decide +kernel

theorem front7974_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 411961361760000 := by apply early_test; decide +kernel

theorem early7974 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 1486357235300000 := by
  have t := stage_sum front7974_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7974_1_0_any (front7974_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7974_2_0_any (front7974_2_1_any none) (front7974_2_2_any none) (front7974_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7974_3_0_any (front7974_3_1_any none) (front7974_3_2_any none) (front7974_3_3_any none) (front7974_3_4_any none) (front7974_3_5_any none) (front7974_3_6_any none) (front7974_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7974 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30127565451531496486094947500 ⟨2,1,4,3⟩ none none none :=
  strict_of early7974 (by decide +kernel)
theorem dead7974 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨2,1,4,3⟩ none none none :=
  certified good7974 later7974 strict7974

theorem early7988 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 1486329548420000 := by
  have t := stage_sum front7974_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7974_1_0_any (front7974_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7974_2_0_any (front7974_2_1_any none) (front7974_2_2_any none) (front7974_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7974_3_0_any (front7974_3_1_any none) (front7974_3_2_any none) (front7974_3_3_any none) (front7974_3_4_any none) (front7974_3_5_any none) (front7974_3_6_any none) (front7974_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7988 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30127565451531496486094947500 ⟨1,2,4,3⟩ none none none :=
  strict_of early7988 (by decide +kernel)
theorem dead7988 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨1,2,4,3⟩ none none none :=
  certified good7974 later7974 strict7988

theorem early8250 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 1485442109660000 := by
  have t := stage_sum front7974_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7974_1_0_any (front7974_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7974_2_0_any (front7974_2_1_any none) (front7974_2_2_any none) (front7974_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7974_3_0_any (front7974_3_1_any none) (front7974_3_2_any none) (front7974_3_3_any none) (front7974_3_4_any none) (front7974_3_5_any none) (front7974_3_6_any none) (front7974_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8250 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30127565451531496486094947500 ⟨1,3,3,3⟩ none none none :=
  strict_of early8250 (by decide +kernel)
theorem dead8250 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨1,3,3,3⟩ none none none :=
  certified good7974 later7974 strict8250

theorem early9760 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 1479521254460000 := by
  have t := stage_sum front7974_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7974_1_0_any (front7974_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7974_2_0_any (front7974_2_1_any none) (front7974_2_2_any none) (front7974_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨135315,135255,125344,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7974_3_0_any (front7974_3_1_any none) (front7974_3_2_any none) (front7974_3_3_any none) (front7974_3_4_any none) (front7974_3_5_any none) (front7974_3_6_any none) (front7974_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9760 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨135315,135255,125344,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30127565451531496486094947500 ⟨2,2,4,2⟩ none none none :=
  strict_of early9760 (by decide +kernel)
theorem dead9760 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨2,2,4,2⟩ none none none :=
  certified good7974 later7974 strict9760

end NDCSGeneral.Q3.Eleven
