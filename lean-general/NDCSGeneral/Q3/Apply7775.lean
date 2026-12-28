import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes7775

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good7775 : good (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later7775 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 576491785038015473717403156250 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify7775_0) (ticket_bound (by decide) verify7775_1) (ticket_bound (by decide) verify7775_2) (ticket_bound (by decide) verify7775_3) (ticket_bound (by decide) verify7775_4) (ticket_bound (by decide) verify7775_5) (ticket_bound (by decide) verify7775_6) (ticket_bound (by decide) verify7775_7) (ticket_bound (by decide) verify7775_8) (ticket_bound (by decide) verify7775_9) (ticket_bound (by decide) verify7775_10) (ticket_bound (by decide) verify7775_11) (ticket_bound (by decide) verify7775_12) (ticket_bound (by decide) verify7775_13) (ticket_bound (by decide) verify7775_14) (ticket_bound (by decide) verify7775_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front7775_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 7986773277600000 := by apply early_test; decide +kernel

theorem front7775_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 5765075158635000 := by apply early_test; decide +kernel

theorem front7775_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1429459587530000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1429459587530000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 4580932451515000 := by apply early_test; decide +kernel

theorem front7775_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1122795939405000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1122795939405000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 888292517085000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 888292517085000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 154754800945000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 154754800945000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3845899671307500 := by apply early_test; decide +kernel

theorem front7775_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 904005177322500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 904005177322500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 714792505822500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 714792505822500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 120546561327500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 120546561327500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 662540004817500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 662540004817500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 111443337742500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 111443337742500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 87762493762500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 87762493762500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11307878307500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11307878307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front7775_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 7940933404560000 := by apply early_test; decide +kernel

theorem front7775_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 7829903446560000 := by apply early_test; decide +kernel

theorem early7775 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 28386381363125000 := by
  have t := stage_sum front7775_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7775_1_0_any (front7775_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7775_2_0_any (front7775_2_1_any none) (front7775_2_2_any none) (front7775_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7775_3_0_any (front7775_3_1_any none) (front7775_3_2_any none) (front7775_3_3_any none) (front7775_3_4_any none) (front7775_3_5_any none) (front7775_3_6_any none) (front7775_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7775 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 576491785038015473717403156250 ⟨2,1,4,3⟩ none none none :=
  strict_of early7775 (by decide +kernel)
theorem dead7775 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2,1,4,3⟩ none none none :=
  certified good7775 later7775 strict7775

theorem early8419 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 28340541490085000 := by
  have t := stage_sum front7775_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7775_1_0_any (front7775_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7775_2_0_any (front7775_2_1_any none) (front7775_2_2_any none) (front7775_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7775_3_0_any (front7775_3_1_any none) (front7775_3_2_any none) (front7775_3_3_any none) (front7775_3_4_any none) (front7775_3_5_any none) (front7775_3_6_any none) (front7775_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8419 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 576491785038015473717403156250 ⟨1,2,4,3⟩ none none none :=
  strict_of early8419 (by decide +kernel)
theorem dead8419 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨1,2,4,3⟩ none none none :=
  certified good7775 later7775 strict8419

theorem early9871 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 28229511532085000 := by
  have t := stage_sum front7775_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front7775_1_0_any (front7775_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front7775_2_0_any (front7775_2_1_any none) (front7775_2_2_any none) (front7775_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ (weightAt ⟨2590935,2614752,2401600,2736000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front7775_3_0_any (front7775_3_1_any none) (front7775_3_2_any none) (front7775_3_3_any none) (front7775_3_4_any none) (front7775_3_5_any none) (front7775_3_6_any none) (front7775_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9871 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2590935,2614752,2401600,2736000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 576491785038015473717403156250 ⟨2,2,4,2⟩ none none none :=
  strict_of early9871 (by decide +kernel)
theorem dead9871 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,4,2,1⟩ ⟨2,2,4,2⟩ none none none :=
  certified good7775 later7775 strict9871

end NDCSGeneral.Q3.Eleven
