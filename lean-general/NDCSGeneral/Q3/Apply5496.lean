import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes5496

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5496 : good (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5496 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1400000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 350896541753970939672239478125 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1400000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify5496_0) (ticket_bound (by decide) verify5496_1) (ticket_bound (by decide) verify5496_2) (ticket_bound (by decide) verify5496_3) (ticket_bound (by decide) verify5496_4) (ticket_bound (by decide) verify5496_5) (ticket_bound (by decide) verify5496_6) (ticket_bound (by decide) verify5496_7) (ticket_bound (by decide) verify5496_8) (ticket_bound (by decide) verify5496_9) (ticket_bound (by decide) verify5496_10) (ticket_bound (by decide) verify5496_11) (ticket_bound (by decide) verify5496_12) (ticket_bound (by decide) verify5496_13) (ticket_bound (by decide) verify5496_14) (ticket_bound (by decide) verify5496_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5496_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 5844265851060000 := by apply early_test; decide +kernel

theorem front5496_1_0_5311 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 4900131599675000 := by apply early_test; decide +kernel

theorem front5496_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1060696206245000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1060696206245000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 2770046894235000 := by apply early_test; decide +kernel

theorem front5496_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 709498700135000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 709498700135000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 495635211735000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 495635211735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 84448015865000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 84448015865000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 2337864378422500 := by apply early_test; decide +kernel

theorem front5496_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 568088206307500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 568088206307500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 398177416787500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 398177416787500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 65780130662500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 65780130662500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 419184429242500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 419184429242500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 69683661007500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 69683661007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 48317267327500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 48317267327500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5496_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 6169766522500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 6169766522500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early5496 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1400000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none ≤ 19777987735230000 := by
  have t := stage_sum front5496_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front5496_1_0_5311 (front5496_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5496_2_0_any (front5496_2_1_any none) (front5496_2_2_any none) (front5496_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨1400000,1400000,1167881,1751750⟩ (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5496_3_0_any (front5496_3_1_any none) (front5496_3_2_any none) (front5496_3_3_any none) (front5496_3_4_any none) (front5496_3_5_any none) (front5496_3_6_any none) (front5496_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5496 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1400000,1400000,1167881,1751750⟩ (four ⟨20,20,30,50⟩ ⟨40,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 350896541753970939672239478125 ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early5496 (by decide +kernel)
theorem dead5496 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good5496 later5496 strict5496

end NDCSGeneral.Q3.Eleven
