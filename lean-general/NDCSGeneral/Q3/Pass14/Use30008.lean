import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Pass14.Whole30008

namespace NDCSGeneral.Q3.Fourteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good30008 : good (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later30008 : sumPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 256748197943810204495388797930125 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify30008_0) (ticket_bound (by decide) verify30008_1) (ticket_bound (by decide) verify30008_2) (ticket_bound (by decide) verify30008_3) (ticket_bound (by decide) verify30008_4) (ticket_bound (by decide) verify30008_5) (ticket_bound (by decide) verify30008_6) (ticket_bound (by decide) verify30008_7) (ticket_bound (by decide) verify30008_8) (ticket_bound (by decide) verify30008_9) (ticket_bound (by decide) verify30008_10) (ticket_bound (by decide) verify30008_11) (ticket_bound (by decide) verify30008_12) (ticket_bound (by decide) verify30008_13) (ticket_bound (by decide) verify30008_14) (ticket_bound (by decide) verify30008_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front30008_0_0_1153 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,1,5,3⟩) [] [] ≤ 3664834717682229000 := by apply early_test; decide +kernel

theorem front30008_1_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩) [] [13] ≤ 2610561248464071500 := by apply early_test; decide +kernel

theorem front30008_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 747667529268796500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 747667529268796500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1961741804027772000 := by apply early_test; decide +kernel

theorem front30008_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 550318765004768000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 550318765004768000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 387762773881485000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 387762773881485000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 71654987279155000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 71654987279155000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1676357639060334000 := by apply early_test; decide +kernel

theorem front30008_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 441738892159214000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 441738892159214000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 311360630467762500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 311360630467762500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 55783781294297500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 55783781294297500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 306517824502422000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 306517824502422000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 53278587449966000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 53278587449966000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 37838199298902500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 37838199298902500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 5203790273717500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 5203790273717500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front30008_1_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩) [] [13] ≤ 2596356646445191500 := by apply early_test; decide +kernel

theorem early1802 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ (some ⟨1,2,4,3⟩) none none ≤ 12882621170114893000 := by
  have t := stage_sum front30008_0_0_1153 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,4,3⟩)) front30008_1_0_1243 (front30008_1_1_any (some ⟨1,2,4,3⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30008_2_0_any (front30008_2_1_any none) (front30008_2_2_any none) (front30008_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30008_3_0_any (front30008_3_1_any none) (front30008_3_2_any none) (front30008_3_3_any none) (front30008_3_4_any none) (front30008_3_5_any none) (front30008_3_6_any none) (front30008_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1802 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 256748197943810204495388797930125 ⟨1,1,5,3⟩ (some ⟨1,2,4,3⟩) none none :=
  strict_of early1802 (by decide +kernel)
theorem dead1802 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ (some ⟨1,2,4,3⟩) none none :=
  certified good30008 later30008 strict1802

theorem early2130 : frontPrice ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,1,5,3⟩ (some ⟨1,2,3,4⟩) none none ≤ 12868416568096013000 := by
  have t := stage_sum front30008_0_0_1153 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 (some ⟨1,2,3,4⟩)) front30008_1_0_1234 (front30008_1_1_any (some ⟨1,2,3,4⟩))) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front30008_2_0_any (front30008_2_1_any none) (front30008_2_2_any none) (front30008_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ (weightAt ⟨1021600020,1126600000,1006081965,821606324⟩ (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front30008_3_0_any (front30008_3_1_any none) (front30008_3_2_any none) (front30008_3_3_any none) (front30008_3_4_any none) (front30008_3_5_any none) (front30008_3_6_any none) (front30008_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2130 : Strict ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1021600020,1126600000,1006081965,821606324⟩ (four ⟨20,20,50,30⟩ ⟨39,23,49,41⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 256748197943810204495388797930125 ⟨1,1,5,3⟩ (some ⟨1,2,3,4⟩) none none :=
  strict_of early2130 (by decide +kernel)
theorem dead2130 : Dead ⟨2,4,6,6⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ ⟨1,1,5,3⟩ (some ⟨1,2,3,4⟩) none none :=
  certified good30008 later30008 strict2130


end NDCSGeneral.Q3.Fourteen
