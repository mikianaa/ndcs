import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9264

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9264 : good (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9264 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 30101625228167087740290469375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9264_0) (ticket_bound (by decide) verify9264_1) (ticket_bound (by decide) verify9264_2) (ticket_bound (by decide) verify9264_3) (ticket_bound (by decide) verify9264_4) (ticket_bound (by decide) verify9264_5) (ticket_bound (by decide) verify9264_6) (ticket_bound (by decide) verify9264_7) (ticket_bound (by decide) verify9264_8) (ticket_bound (by decide) verify9264_9) (ticket_bound (by decide) verify9264_10) (ticket_bound (by decide) verify9264_11) (ticket_bound (by decide) verify9264_12) (ticket_bound (by decide) verify9264_13) (ticket_bound (by decide) verify9264_14) (ticket_bound (by decide) verify9264_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9264_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 418685481240000 := by apply early_test; decide +kernel

theorem front9264_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 301714028850000 := by apply early_test; decide +kernel

theorem front9264_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 74458343180000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 74458343180000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 239648428630000 := by apply early_test; decide +kernel

theorem front9264_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 58555020660000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 58555020660000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 46398064980000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 46398064980000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 8045168740000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 8045168740000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 201258432435000 := by apply early_test; decide +kernel

theorem front9264_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 47126344155000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 47126344155000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 37319897835000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 37319897835000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 6266633615000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 6266633615000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 34590599895000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 34590599895000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 5793388395000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 5793388395000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 4568322555000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 4568322555000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 587690975000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 587690975000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9264_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 418657794360000 := by apply early_test; decide +kernel

theorem front9264_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 412219136160000 := by apply early_test; decide +kernel

theorem early9264 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 1485015846140000 := by
  have t := stage_sum front9264_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9264_1_0_any (front9264_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9264_2_0_any (front9264_2_1_any none) (front9264_2_2_any none) (front9264_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9264_3_0_any (front9264_3_1_any none) (front9264_3_2_any none) (front9264_3_3_any none) (front9264_3_4_any none) (front9264_3_5_any none) (front9264_3_6_any none) (front9264_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9264 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30101625228167087740290469375 ⟨2,1,4,3⟩ none none none :=
  strict_of early9264 (by decide +kernel)
theorem dead9264 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨2,1,4,3⟩ none none none :=
  certified good9264 later9264 strict9264

theorem early9270 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 1484988159260000 := by
  have t := stage_sum front9264_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9264_1_0_any (front9264_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9264_2_0_any (front9264_2_1_any none) (front9264_2_2_any none) (front9264_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9264_3_0_any (front9264_3_1_any none) (front9264_3_2_any none) (front9264_3_3_any none) (front9264_3_4_any none) (front9264_3_5_any none) (front9264_3_6_any none) (front9264_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9270 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30101625228167087740290469375 ⟨1,2,4,3⟩ none none none :=
  strict_of early9270 (by decide +kernel)
theorem dead9270 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨1,2,4,3⟩ none none none :=
  certified good9264 later9264 strict9270

theorem early10917 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 1478549501060000 := by
  have t := stage_sum front9264_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front9264_1_0_any (front9264_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9264_2_0_any (front9264_2_1_any none) (front9264_2_2_any none) (front9264_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ (weightAt ⟨135585,135525,125104,144000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9264_3_0_any (front9264_3_1_any none) (front9264_3_2_any none) (front9264_3_3_any none) (front9264_3_4_any none) (front9264_3_5_any none) (front9264_3_6_any none) (front9264_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10917 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨135585,135525,125104,144000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 30101625228167087740290469375 ⟨2,2,4,2⟩ none none none :=
  strict_of early10917 (by decide +kernel)
theorem dead10917 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,4,2,2⟩ ⟨2,2,4,2⟩ none none none :=
  certified good9264 later9264 strict10917

end NDCSGeneral.Q3.Eleven
