import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes9632

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good9632 : good (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later9632 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨600000,600000,628859,808500⟩ (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 164183704680741207110121598125 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨600000,600000,628859,808500⟩ (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify9632_0) (ticket_bound (by decide) verify9632_1) (ticket_bound (by decide) verify9632_2) (ticket_bound (by decide) verify9632_3) (ticket_bound (by decide) verify9632_4) (ticket_bound (by decide) verify9632_5) (ticket_bound (by decide) verify9632_6) (ticket_bound (by decide) verify9632_7) (ticket_bound (by decide) verify9632_8) (ticket_bound (by decide) verify9632_9) (ticket_bound (by decide) verify9632_10) (ticket_bound (by decide) verify9632_11) (ticket_bound (by decide) verify9632_12) (ticket_bound (by decide) verify9632_13) (ticket_bound (by decide) verify9632_14) (ticket_bound (by decide) verify9632_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front9632_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 2697353469720000 := by apply early_test; decide +kernel

theorem front9632_1_0_1153 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 1927605343625000 := by apply early_test; decide +kernel

theorem front9632_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 466082576635000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 466082576635000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1279787169825000 := by apply early_test; decide +kernel

theorem front9632_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 328427788815000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 328427788815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 243744418915000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 243744418915000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 40877089305000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 40877089305000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1090492904242500 := by apply early_test; decide +kernel

theorem front9632_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 262896937627500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 262896937627500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 195679130337500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 195679130337500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 31833727192500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 31833727192500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 193911958342500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 193911958342500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 32181588007500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 32181588007500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 23624246397500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 23624246397500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front9632_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 2979311212500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 2979311212500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early9632 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨600000,600000,628859,808500⟩ (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none ≤ 8817477660200000 := by
  have t := stage_sum front9632_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front9632_1_0_1153 (front9632_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front9632_2_0_any (front9632_2_1_any none) (front9632_2_2_any none) (front9632_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨600000,600000,628859,808500⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front9632_3_0_any (front9632_3_1_any none) (front9632_3_2_any none) (front9632_3_3_any none) (front9632_3_4_any none) (front9632_3_5_any none) (front9632_3_6_any none) (front9632_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9632 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨600000,600000,628859,808500⟩ (four ⟨20,20,30,50⟩ ⟨30,30,50,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 164183704680741207110121598125 ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early9632 (by decide +kernel)
theorem dead9632 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good9632 later9632 strict9632

end NDCSGeneral.Q3.Eleven
