import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8703

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8703 : good (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8703 : sumPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 478568489016027537116920538125 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8703_0) (ticket_bound (by decide) verify8703_1) (ticket_bound (by decide) verify8703_2) (ticket_bound (by decide) verify8703_3) (ticket_bound (by decide) verify8703_4) (ticket_bound (by decide) verify8703_5) (ticket_bound (by decide) verify8703_6) (ticket_bound (by decide) verify8703_7) (ticket_bound (by decide) verify8703_8) (ticket_bound (by decide) verify8703_9) (ticket_bound (by decide) verify8703_10) (ticket_bound (by decide) verify8703_11) (ticket_bound (by decide) verify8703_12) (ticket_bound (by decide) verify8703_13) (ticket_bound (by decide) verify8703_14) (ticket_bound (by decide) verify8703_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8703_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 6971719079780000 := by apply early_test; decide +kernel

theorem front8703_1_0_5311 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩) [] [13] ≤ 6611746908325000 := by apply early_test; decide +kernel

theorem front8703_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1572227944495000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1572227944495000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 3695048527835000 := by apply early_test; decide +kernel

theorem front8703_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1056934204505000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1056934204505000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 665706581985000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 665706581985000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 122654211115000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 122654211115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3094890256417500 := by apply early_test; decide +kernel

theorem front8703_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 848581217072500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 848581217072500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 534747113692500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 534747113692500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 95547060297500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 95547060297500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 572394324397500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 572394324397500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 102510013892500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 102510013892500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 66858157312500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 66858157312500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 8967617157500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 8967617157500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8703_1_0_4411 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩) [] [13] ≤ 6178211738725000 := by apply early_test; decide +kernel

theorem front8703_1_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 6078828569125000 := by apply early_test; decide +kernel

theorem front8703_1_0_4312 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩) [] [13] ≤ 5819276400925000 := by apply early_test; decide +kernel

theorem front8703_1_0_4321 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩) [] [13] ≤ 5796362444665000 := by apply early_test; decide +kernel

theorem front8703_1_0_4222 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩) [] [13] ≤ 5618900920945000 := by apply early_test; decide +kernel

theorem front8703_1_0_3412 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩) [] [13] ≤ 5385741231325000 := by apply early_test; decide +kernel

theorem front8703_1_0_3421 : quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩) [] [13] ≤ 5362827275065000 := by apply early_test; decide +kernel

theorem early8703 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none ≤ 26020533218280000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨5,3,1,1⟩)) front8703_1_0_5311 (front8703_1_1_any (some ⟨5,3,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8703 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  strict_of early8703 (by decide +kernel)
theorem dead8703 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨5,3,1,1⟩) none none :=
  certified good8703 later8703 strict8703

theorem early14458 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none ≤ 25586998048680000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,4,1,1⟩)) front8703_1_0_4411 (front8703_1_1_any (some ⟨4,4,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict14458 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  strict_of early14458 (by decide +kernel)
theorem dead14458 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,4,1,1⟩) none none :=
  certified good8703 later8703 strict14458

theorem early15263 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none ≤ 25487614879080000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front8703_1_0_3511 (front8703_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict15263 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early15263 (by decide +kernel)
theorem dead15263 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good8703 later8703 strict15263

theorem early16383 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none ≤ 25228062710880000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,1,2⟩)) front8703_1_0_4312 (front8703_1_1_any (some ⟨4,3,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16383 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  strict_of early16383 (by decide +kernel)
theorem dead16383 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,1,2⟩) none none :=
  certified good8703 later8703 strict16383

theorem early16446 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none ≤ 25205148754620000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,3,2,1⟩)) front8703_1_0_4321 (front8703_1_1_any (some ⟨4,3,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16446 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  strict_of early16446 (by decide +kernel)
theorem dead16446 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,3,2,1⟩) none none :=
  certified good8703 later8703 strict16446

theorem early16768 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none ≤ 25027687230900000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨4,2,2,2⟩)) front8703_1_0_4222 (front8703_1_1_any (some ⟨4,2,2,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16768 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  strict_of early16768 (by decide +kernel)
theorem dead16768 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨4,2,2,2⟩) none none :=
  certified good8703 later8703 strict16768

theorem early16915 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none ≤ 24794527541280000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,1,2⟩)) front8703_1_0_3412 (front8703_1_1_any (some ⟨3,4,1,2⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16915 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  strict_of early16915 (by decide +kernel)
theorem dead16915 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,4,1,2⟩) none none :=
  certified good8703 later8703 strict16915

theorem early16921 : frontPrice ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none ≤ 24771613585020000 := by
  have t := stage_sum front8703_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,4,2,1⟩)) front8703_1_0_3421 (front8703_1_1_any (some ⟨3,4,2,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8703_2_0_any (front8703_2_1_any none) (front8703_2_2_any none) (front8703_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ (weightAt ⟨1968408,2520000,1396460,1692405⟩ (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8703_3_0_any (front8703_3_1_any none) (front8703_3_2_any none) (front8703_3_3_any none) (front8703_3_4_any none) (front8703_3_5_any none) (front8703_3_6_any none) (front8703_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict16921 : Strict ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1968408,2520000,1396460,1692405⟩ (four ⟨20,20,31,50⟩ ⟨30,40,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 478568489016027537116920538125 ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  strict_of early16921 (by decide +kernel)
theorem dead16921 : Dead ⟨3,3,6,6⟩ ⟨3,5,1,1⟩ ⟨4,4,1,1⟩ ⟨1,1,3,5⟩ (some ⟨3,4,2,1⟩) none none :=
  certified good8703 later8703 strict16921

end NDCSGeneral.Q3.Eleven
