import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30006

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30006 : good (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30006 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 523946046636450318451939180625 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30006_0) (ticket_bound (by decide) verify30006_1) (ticket_bound (by decide) verify30006_2) (ticket_bound (by decide) verify30006_3) (ticket_bound (by decide) verify30006_4) (ticket_bound (by decide) verify30006_5) (ticket_bound (by decide) verify30006_6) (ticket_bound (by decide) verify30006_7) (ticket_bound (by decide) verify30006_8) (ticket_bound (by decide) verify30006_9) (ticket_bound (by decide) verify30006_10) (ticket_bound (by decide) verify30006_11) (ticket_bound (by decide) verify30006_12) (ticket_bound (by decide) verify30006_13) (ticket_bound (by decide) verify30006_14) (ticket_bound (by decide) verify30006_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30006_0_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 7379011414320000 := by apply early_test; decide +kernel

theorem front30006_1_0_1135 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩) [] [13] ≤ 4815780371610000 := by apply early_test; decide +kernel

theorem front30006_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 1392372757620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 1392372757620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 3997167336035000 := by apply early_test; decide +kernel

theorem front30006_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1105356523150000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1105356523150000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 830172424510000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 830172424510000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 153689367680000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 153689367680000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 3372835851785000 := by apply early_test; decide +kernel

theorem front30006_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 886815885495000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 886815885495000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 666421696975000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 666421696975000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 119621986735000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 119621986735000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 614314114745000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 614314114745000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 106564222095000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 106564222095000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 80425816615000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 80425816615000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 11135374255000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 11135374255000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30006_1_0_1144 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩) [] [13] ≤ 4773636725780000 := by apply early_test; decide +kernel

theorem front30006_1_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩) [] [13] ≤ 4731493079950000 := by apply early_test; decide +kernel

theorem early1766 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none ≤ 25531685143625000 := by
  have t := stage_sum front30006_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,3,5⟩)) front30006_1_0_1135 (front30006_1_1_any (some ⟨1,1,3,5⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30006_2_0_any (front30006_2_1_any none) (front30006_2_2_any none) (front30006_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30006_3_0_any (front30006_3_1_any none) (front30006_3_2_any none) (front30006_3_3_any none) (front30006_3_4_any none) (front30006_3_5_any none) (front30006_3_6_any none) (front30006_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1766 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 523946046636450318451939180625 ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  strict_of early1766 (by decide +kernel)
theorem dead1766 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ (some ⟨1,1,3,5⟩) none none :=
  certified good30006 later30006 strict1766

theorem early2178 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none ≤ 25489541497795000 := by
  have t := stage_sum front30006_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,4,4⟩)) front30006_1_0_1144 (front30006_1_1_any (some ⟨1,1,4,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30006_2_0_any (front30006_2_1_any none) (front30006_2_2_any none) (front30006_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30006_3_0_any (front30006_3_1_any none) (front30006_3_2_any none) (front30006_3_3_any none) (front30006_3_4_any none) (front30006_3_5_any none) (front30006_3_6_any none) (front30006_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2178 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 523946046636450318451939180625 ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  strict_of early2178 (by decide +kernel)
theorem dead2178 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ (some ⟨1,1,4,4⟩) none none :=
  certified good30006 later30006 strict2178

theorem early2614 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none ≤ 25447397851965000 := by
  have t := stage_sum front30006_0_0_1135 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,1,5,3⟩)) front30006_1_0_1153 (front30006_1_1_any (some ⟨1,1,5,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30006_2_0_any (front30006_2_1_any none) (front30006_2_2_any none) (front30006_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ (weightAt ⟨2003400,2240000,1758064,2198625⟩ (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30006_3_0_any (front30006_3_1_any none) (front30006_3_2_any none) (front30006_3_3_any none) (front30006_3_4_any none) (front30006_3_5_any none) (front30006_3_6_any none) (front30006_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2614 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨2003400,2240000,1758064,2198625⟩ (four ⟨20,20,30,50⟩ ⟨34,20,50,58⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 523946046636450318451939180625 ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  strict_of early2614 (by decide +kernel)
theorem dead2614 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,3,2,2⟩ ⟨1,1,3,5⟩ (some ⟨1,1,5,3⟩) none none :=
  certified good30006 later30006 strict2614


end NDCSGeneral.Q3.Fourteen
