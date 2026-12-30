import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7345

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7345 : good (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7345 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 14961182388779462763827603125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7345_0) (ticket_bound (by decide) verify7345_1) (ticket_bound (by decide) verify7345_2) (ticket_bound (by decide) verify7345_3) (ticket_bound (by decide) verify7345_4) (ticket_bound (by decide) verify7345_5) (ticket_bound (by decide) verify7345_6) (ticket_bound (by decide) verify7345_7) (ticket_bound (by decide) verify7345_8) (ticket_bound (by decide) verify7345_9) (ticket_bound (by decide) verify7345_10) (ticket_bound (by decide) verify7345_11) (ticket_bound (by decide) verify7345_12) (ticket_bound (by decide) verify7345_13) (ticket_bound (by decide) verify7345_14) (ticket_bound (by decide) verify7345_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7345_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 208739742120000 := by apply early_test; decide +kernel

theorem front7345_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 149982693120000 := by apply early_test; decide +kernel

theorem front7345_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 36927880080000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 36927880080000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 119517213100000 := by apply early_test; decide +kernel

theorem front7345_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 29126068890000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 29126068890000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 23070357450000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 23070357450000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 3970956050000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 3970956050000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 100594721730000 := by apply early_test; decide +kernel

theorem front7345_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 23418843180000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 23418843180000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 18538239540000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 18538239540000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3092850790000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3092850790000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 17181159690000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 17181159690000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 2859265140000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 2859265140000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 2253281340000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 2253281340000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 289822990000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 289822990000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7345_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 208725898680000 := by apply early_test; decide +kernel

theorem front7345_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 204852891360000 := by apply early_test; decide +kernel

theorem front7345_0_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,4,4⟩) [] [] ≤ 265368985440000 := by apply early_test; decide +kernel

theorem front7345_1_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩) [] [13] ≤ 107961012770000 := by apply early_test; decide +kernel

theorem front7345_1_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩) [] [13] ≤ 109470000770000 := by apply early_test; decide +kernel

theorem front7345_1_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩) [] [13] ≤ 109351276255000 := by apply early_test; decide +kernel

theorem front7345_1_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩) [] [13] ≤ 107728318555000 := by apply early_test; decide +kernel

theorem front7345_1_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩) [] [13] ≤ 108023906055000 := by apply early_test; decide +kernel

theorem front7345_1_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩) [] [13] ≤ 106400948355000 := by apply early_test; decide +kernel

theorem early7345 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 739563095210000 := by
  have t := stage_sum front7345_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7345_1_0_any (front7345_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7345 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨2,1,4,3⟩ none none none :=
  strict_of early7345 (by decide +kernel)
theorem dead7345 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨2,1,4,3⟩ none none none :=
  certified good7345 later7345 strict7345

theorem early7351 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 739549251770000 := by
  have t := stage_sum front7345_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7345_1_0_any (front7345_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7351 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,2,4,3⟩ none none none :=
  strict_of early7351 (by decide +kernel)
theorem dead7351 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,2,4,3⟩ none none none :=
  certified good7345 later7345 strict7351

theorem early9339 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 735676244450000 := by
  have t := stage_sum front7345_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7345_1_0_any (front7345_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9339 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨2,2,4,2⟩ none none none :=
  strict_of early9339 (by decide +kernel)
theorem dead9339 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨2,2,4,2⟩ none none none :=
  certified good7345 later7345 strict9339

theorem early9444 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨2,2,3,3⟩) none none ≤ 754170658180000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,3,3⟩)) front7345_1_0_2233 (front7345_1_1_any (some ⟨2,2,3,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9444 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨2,2,3,3⟩) none none :=
  strict_of early9444 (by decide +kernel)
theorem dead9444 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨2,2,3,3⟩) none none :=
  certified good7345 later7345 strict9444

theorem early9838 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨2,2,4,2⟩) none none ≤ 755679646180000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,2,4,2⟩)) front7345_1_0_2242 (front7345_1_1_any (some ⟨2,2,4,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9838 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨2,2,4,2⟩) none none :=
  strict_of early9838 (by decide +kernel)
theorem dead9838 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨2,2,4,2⟩) none none :=
  certified good7345 later7345 strict9838

theorem early10339 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨2,3,2,3⟩) none none ≤ 755560921665000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,2,3⟩)) front7345_1_0_2323 (front7345_1_1_any (some ⟨2,3,2,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict10339 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨2,3,2,3⟩) none none :=
  strict_of early10339 (by decide +kernel)
theorem dead10339 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨2,3,2,3⟩) none none :=
  certified good7345 later7345 strict10339

theorem early11137 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨3,2,2,3⟩) none none ≤ 753937963965000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,2,3⟩)) front7345_1_0_3223 (front7345_1_1_any (some ⟨3,2,2,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11137 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨3,2,2,3⟩) none none :=
  strict_of early11137 (by decide +kernel)
theorem dead11137 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨3,2,2,3⟩) none none :=
  certified good7345 later7345 strict11137

theorem early12109 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨2,3,3,2⟩) none none ≤ 754233551465000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨2,3,3,2⟩)) front7345_1_0_2332 (front7345_1_1_any (some ⟨2,3,3,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12109 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨2,3,3,2⟩) none none :=
  strict_of early12109 (by decide +kernel)
theorem dead12109 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨2,3,3,2⟩) none none :=
  certified good7345 later7345 strict12109

theorem early12848 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none ≤ 752610593765000 := by
  have t := stage_sum front7345_0_0_1144 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,2,3,2⟩)) front7345_1_0_3232 (front7345_1_1_any (some ⟨3,2,3,2⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7345_2_0_any (front7345_2_1_any none) (front7345_2_2_any none) (front7345_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ (weightAt ⟨67065,67035,62392,72000⟩ (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7345_3_0_any (front7345_3_1_any none) (front7345_3_2_any none) (front7345_3_3_any none) (front7345_3_4_any none) (front7345_3_5_any none) (front7345_3_6_any none) (front7345_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict12848 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨67065,67035,62392,72000⟩ (four ⟨34,34,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 14961182388779462763827603125 ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none :=
  strict_of early12848 (by decide +kernel)
theorem dead12848 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨2,2,2,4⟩ ⟨1,1,4,4⟩ (some ⟨3,2,3,2⟩) none none :=
  certified good7345 later7345 strict12848

end NDCSGeneral.Q3.Eleven
