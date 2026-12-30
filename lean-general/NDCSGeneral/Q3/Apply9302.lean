import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9302

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9302 : good (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9302 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨27345032,34440000,23762739,28958930⟩ (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 7272296829895489742464058497250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨27345032,34440000,23762739,28958930⟩ (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9302_0) (ticket_bound (by decide) verify9302_1) (ticket_bound (by decide) verify9302_2) (ticket_bound (by decide) verify9302_3) (ticket_bound (by decide) verify9302_4) (ticket_bound (by decide) verify9302_5) (ticket_bound (by decide) verify9302_6) (ticket_bound (by decide) verify9302_7) (ticket_bound (by decide) verify9302_8) (ticket_bound (by decide) verify9302_9) (ticket_bound (by decide) verify9302_10) (ticket_bound (by decide) verify9302_11) (ticket_bound (by decide) verify9302_12) (ticket_bound (by decide) verify9302_13) (ticket_bound (by decide) verify9302_14) (ticket_bound (by decide) verify9302_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9302_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 103780236586026000 := by apply early_test; decide +kernel

theorem front9302_1_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 73854394404531000 := by apply early_test; decide +kernel

theorem front9302_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 20920562662870000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 20920562662870000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 54365798841414000 := by apply early_test; decide +kernel

theorem front9302_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 15899382141459000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 15899382141459000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 11214151425128000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 11214151425128000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2071207626835000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2071207626835000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 46720512700303000 := by apply early_test; decide +kernel

theorem front9302_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 12753294413597500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 12753294413597500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 9004351468988000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 9004351468988000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1612493760127500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1612493760127500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 8502579297295000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 8502579297295000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1530201137273500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1530201137273500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1089760452980000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1089760452980000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9302_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 150464847067500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 150464847067500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early9302 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨27345032,34440000,23762739,28958930⟩ (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none ≤ 363469391765895000 := by
  have t := stage_sum front9302_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front9302_1_0_1153 (front9302_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9302_2_0_any (front9302_2_1_any none) (front9302_2_2_any none) (front9302_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ (weightAt ⟨27345032,34440000,23762739,28958930⟩ (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9302_3_0_any (front9302_3_1_any none) (front9302_3_2_any none) (front9302_3_3_any none) (front9302_3_4_any none) (front9302_3_5_any none) (front9302_3_6_any none) (front9302_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9302 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨27345032,34440000,23762739,28958930⟩ (four ⟨20,20,31,50⟩ ⟨23,27,50,47⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 7272296829895489742464058497250 ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early9302 (by decide +kernel)
theorem dead9302 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨3,5,1,1⟩ ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good9302 later9302 strict9302

end NDCSGeneral.Q3.Eleven
