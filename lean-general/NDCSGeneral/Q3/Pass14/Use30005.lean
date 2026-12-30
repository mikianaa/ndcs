import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30005

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30005 : good (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30005 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 524144412317273442889998452500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30005_0) (ticket_bound (by decide) verify30005_1) (ticket_bound (by decide) verify30005_2) (ticket_bound (by decide) verify30005_3) (ticket_bound (by decide) verify30005_4) (ticket_bound (by decide) verify30005_5) (ticket_bound (by decide) verify30005_6) (ticket_bound (by decide) verify30005_7) (ticket_bound (by decide) verify30005_8) (ticket_bound (by decide) verify30005_9) (ticket_bound (by decide) verify30005_10) (ticket_bound (by decide) verify30005_11) (ticket_bound (by decide) verify30005_12) (ticket_bound (by decide) verify30005_13) (ticket_bound (by decide) verify30005_14) (ticket_bound (by decide) verify30005_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30005_0_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 7379011414320000 := by apply early_test; decide +kernel

theorem front30005_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 4807519213705000 := by apply early_test; decide +kernel

theorem front30005_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1384111599715000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1384111599715000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 3997167336035000 := by apply early_test; decide +kernel

theorem front30005_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1096871816095000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1096871816095000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 835872639855000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 835872639855000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 152829492125000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 152829492125000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3385786808292500 := by apply early_test; decide +kernel

theorem front30005_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 880277966827500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 880277966827500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 670783863987500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 670783863987500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 118961130632500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 118961130632500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 618483729672500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 618483729672500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 106015508407500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 106015508407500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 80764302207500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 80764302207500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11081489132500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11081489132500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30005_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 4774119850565000 := by apply early_test; decide +kernel

theorem front30005_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 4740720487425000 := by apply early_test; decide +kernel

theorem early1664 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none ≤ 25525538311010000 := by
  have t := stage_sum front30005_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front30005_1_0_1135 (front30005_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30005_2_0_any (front30005_2_1_any none) (front30005_2_2_any none) (front30005_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30005_3_0_any (front30005_3_1_any none) (front30005_3_2_any none) (front30005_3_3_any none) (front30005_3_4_any none) (front30005_3_5_any none) (front30005_3_6_any none) (front30005_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1664 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 524144412317273442889998452500 ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early1664 (by decide +kernel)
theorem dead1664 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good30005 later30005 strict1664

theorem early2095 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none ≤ 25492138947870000 := by
  have t := stage_sum front30005_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front30005_1_0_1144 (front30005_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30005_2_0_any (front30005_2_1_any none) (front30005_2_2_any none) (front30005_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30005_3_0_any (front30005_3_1_any none) (front30005_3_2_any none) (front30005_3_3_any none) (front30005_3_4_any none) (front30005_3_5_any none) (front30005_3_6_any none) (front30005_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2095 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 524144412317273442889998452500 ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early2095 (by decide +kernel)
theorem dead2095 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good30005 later30005 strict2095

theorem early2522 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none ≤ 25458739584730000 := by
  have t := stage_sum front30005_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front30005_1_0_1153 (front30005_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30005_2_0_any (front30005_2_1_any none) (front30005_2_2_any none) (front30005_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30005_3_0_any (front30005_3_1_any none) (front30005_3_2_any none) (front30005_3_3_any none) (front30005_3_4_any none) (front30005_3_5_any none) (front30005_3_6_any none) (front30005_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2522 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 524144412317273442889998452500 ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early2522 (by decide +kernel)
theorem dead2522 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good30005 later30005 strict2522


end NDCSGeneral.Q3.Fourteen
