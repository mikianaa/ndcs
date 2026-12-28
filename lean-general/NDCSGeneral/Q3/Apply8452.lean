import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes8452

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good8452 : good (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later8452 : sumPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,350000,269511,404250⟩ (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 81487178499669420741676686250 := by
  rw [sum16]
  have t := bound4 (due ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,350000,269511,404250⟩ (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify8452_0) (ticket_bound (by decide) verify8452_1) (ticket_bound (by decide) verify8452_2) (ticket_bound (by decide) verify8452_3) (ticket_bound (by decide) verify8452_4) (ticket_bound (by decide) verify8452_5) (ticket_bound (by decide) verify8452_6) (ticket_bound (by decide) verify8452_7) (ticket_bound (by decide) verify8452_8) (ticket_bound (by decide) verify8452_9) (ticket_bound (by decide) verify8452_10) (ticket_bound (by decide) verify8452_11) (ticket_bound (by decide) verify8452_12) (ticket_bound (by decide) verify8452_13) (ticket_bound (by decide) verify8452_14) (ticket_bound (by decide) verify8452_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front8452_0_0_1135 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,3,5⟩) [] [] ≤ 1348676734860000 := by apply early_test; decide +kernel

theorem front8452_1_0_3511 : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩) [] [13] ≤ 1043415349925000 := by apply early_test; decide +kernel

theorem front8452_1_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 246263547595000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 246263547595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_2_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 640876533285000 := by apply early_test; decide +kernel

theorem front8452_2_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 163735046185000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 163735046185000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_2_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 115596125785000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 115596125785000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_2_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 19597849815000 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 19597849815000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_0_any : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 539518193097500 := by apply early_test; decide +kernel

theorem front8452_3_1_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 131100999532500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 131100999532500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_2_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 92825740412500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 92825740412500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_3_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 15264520537500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 15264520537500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_4_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 96741512517500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 96741512517500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_5_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 16081335232500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 16081335232500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_6_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 11228475152500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 11228475152500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front8452_3_7_any (a : Option Vec) : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 1430744197500 := by
  have e : quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 1430744197500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem early8452 : frontPrice ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,350000,269511,404250⟩ (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none ≤ 4482352708130000 := by
  have t := stage_sum front8452_0_0_1135 (bound1 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨3,5,1,1⟩)) front8452_1_0_3511 (front8452_1_1_any (some ⟨3,5,1,1⟩))) (bound2 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front8452_2_0_any (front8452_2_1_any none) (front8452_2_2_any none) (front8452_2_3_any none)) (bound3 (quoteEarly ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨300000,350000,269511,404250⟩ (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front8452_3_0_any (front8452_3_1_any none) (front8452_3_2_any none) (front8452_3_3_any none) (front8452_3_4_any none) (front8452_3_5_any none) (front8452_3_6_any none) (front8452_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8452 : Strict ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨300000,350000,269511,404250⟩ (four ⟨20,20,30,50⟩ ⟨30,50,30,30⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 81487178499669420741676686250 ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  strict_of early8452 (by decide +kernel)
theorem dead8452 : Dead ⟨3,3,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,1,3,5⟩ (some ⟨3,5,1,1⟩) none none :=
  certified good8452 later8452 strict8452

end NDCSGeneral.Q3.Eleven
