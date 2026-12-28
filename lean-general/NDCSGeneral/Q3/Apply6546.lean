import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes6546

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good6546 : good (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later6546 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 156758019240377948622645502500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify6546_0) (ticket_bound (by decide) verify6546_1) (ticket_bound (by decide) verify6546_2) (ticket_bound (by decide) verify6546_3) (ticket_bound (by decide) verify6546_4) (ticket_bound (by decide) verify6546_5) (ticket_bound (by decide) verify6546_6) (ticket_bound (by decide) verify6546_7) (ticket_bound (by decide) verify6546_8) (ticket_bound (by decide) verify6546_9) (ticket_bound (by decide) verify6546_10) (ticket_bound (by decide) verify6546_11) (ticket_bound (by decide) verify6546_12) (ticket_bound (by decide) verify6546_13) (ticket_bound (by decide) verify6546_14) (ticket_bound (by decide) verify6546_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front6546_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 2197768092000000 := by apply early_test; decide +kernel

theorem front6546_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 1566542048760000 := by apply early_test; decide +kernel

theorem front6546_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 380208247510000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 380208247510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1249200017830000 := by apply early_test; decide +kernel

theorem front6546_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 298634109100000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 298634109100000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 243876971145000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 243876971145000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 41259734825000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 41259734825000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1051015209450000 := by apply early_test; decide +kernel

theorem front6546_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 240221596335000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 240221596335000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 196066103475000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 196066103475000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 32144631580000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 32144631580000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 181720399290000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 181720399290000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 29717588355000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 29717588355000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 23917653255000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 23917653255000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3020112880000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3020112880000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6546_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 2197733483400000 := by apply early_test; decide +kernel

theorem front6546_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 2169602101680000 := by apply early_test; decide +kernel

theorem front6546_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 2255641759800000 := by apply early_test; decide +kernel

theorem early6546 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 7735312515790000 := by
  have t := stage_sum front6546_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6546_1_0_any (front6546_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6546_2_0_any (front6546_2_1_any none) (front6546_2_2_any none) (front6546_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6546_3_0_any (front6546_3_1_any none) (front6546_3_2_any none) (front6546_3_3_any none) (front6546_3_4_any none) (front6546_3_5_any none) (front6546_3_6_any none) (front6546_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6546 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 156758019240377948622645502500 ⟨2,1,3,4⟩ none none none :=
  strict_of early6546 (by decide +kernel)
theorem dead6546 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨2,1,3,4⟩ none none none :=
  certified good6546 later6546 strict6546

theorem early6550 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 7735277907190000 := by
  have t := stage_sum front6546_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6546_1_0_any (front6546_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6546_2_0_any (front6546_2_1_any none) (front6546_2_2_any none) (front6546_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6546_3_0_any (front6546_3_1_any none) (front6546_3_2_any none) (front6546_3_3_any none) (front6546_3_4_any none) (front6546_3_5_any none) (front6546_3_6_any none) (front6546_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6550 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 156758019240377948622645502500 ⟨1,2,3,4⟩ none none none :=
  strict_of early6550 (by decide +kernel)
theorem dead6550 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨1,2,3,4⟩ none none none :=
  certified good6546 later6546 strict6550

theorem early7971 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 7707146525470000 := by
  have t := stage_sum front6546_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6546_1_0_any (front6546_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6546_2_0_any (front6546_2_1_any none) (front6546_2_2_any none) (front6546_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6546_3_0_any (front6546_3_1_any none) (front6546_3_2_any none) (front6546_3_3_any none) (front6546_3_4_any none) (front6546_3_5_any none) (front6546_3_6_any none) (front6546_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7971 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 156758019240377948622645502500 ⟨2,2,2,4⟩ none none none :=
  strict_of early7971 (by decide +kernel)
theorem dead7971 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨2,2,2,4⟩ none none none :=
  certified good6546 later6546 strict7971

theorem early8263 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 7793186183590000 := by
  have t := stage_sum front6546_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6546_1_0_any (front6546_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6546_2_0_any (front6546_2_1_any none) (front6546_2_2_any none) (front6546_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ (weightAt ⟨701025,700950,609624,800000⟩ (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6546_3_0_any (front6546_3_1_any none) (front6546_3_2_any none) (front6546_3_3_any none) (front6546_3_4_any none) (front6546_3_5_any none) (front6546_3_6_any none) (front6546_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8263 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨701025,700950,609624,800000⟩ (four ⟨34,34,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 156758019240377948622645502500 ⟨3,3,1,3⟩ none none none :=
  strict_of early8263 (by decide +kernel)
theorem dead8263 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,2,2,2⟩ ⟨3,3,1,3⟩ none none none :=
  certified good6546 later6546 strict8263

end NDCSGeneral.Q3.Eleven
