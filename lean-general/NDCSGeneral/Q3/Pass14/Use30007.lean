import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30007

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30007 : good (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30007 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 524481357268643414630460130625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30007_0) (ticket_bound (by decide) verify30007_1) (ticket_bound (by decide) verify30007_2) (ticket_bound (by decide) verify30007_3) (ticket_bound (by decide) verify30007_4) (ticket_bound (by decide) verify30007_5) (ticket_bound (by decide) verify30007_6) (ticket_bound (by decide) verify30007_7) (ticket_bound (by decide) verify30007_8) (ticket_bound (by decide) verify30007_9) (ticket_bound (by decide) verify30007_10) (ticket_bound (by decide) verify30007_11) (ticket_bound (by decide) verify30007_12) (ticket_bound (by decide) verify30007_13) (ticket_bound (by decide) verify30007_14) (ticket_bound (by decide) verify30007_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30007_0_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 7379011414320000 := by apply early_test; decide +kernel

theorem front30007_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 4815780371610000 := by apply early_test; decide +kernel

theorem front30007_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1392372757620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1392372757620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 4016267669035000 := by apply early_test; decide +kernel

theorem front30007_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1105356523150000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1105356523150000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 830172424510000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 830172424510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 153689367680000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 153689367680000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3372836443285000 := by apply early_test; decide +kernel

theorem front30007_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 886816476995000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 886816476995000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 666422288475000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 666422288475000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 119622578235000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 119622578235000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 614314706245000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 614314706245000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 106564813595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 106564813595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 80426408115000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 80426408115000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30007_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11135965755000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11135965755000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early2145 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none ≤ 25550790208625000 := by
  have t := stage_sum front30007_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front30007_1_0_1135 (front30007_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30007_2_0_any (front30007_2_1_any none) (front30007_2_2_any none) (front30007_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30007_3_0_any (front30007_3_1_any none) (front30007_3_2_any none) (front30007_3_3_any none) (front30007_3_4_any none) (front30007_3_5_any none) (front30007_3_6_any none) (front30007_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2145 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 524481357268643414630460130625 ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early2145 (by decide +kernel)
theorem dead2145 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨4,2,2,2⟩ ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good30007 later30007 strict2145


end NDCSGeneral.Q3.Fourteen
