import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes11239

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good11239 : good (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later11239 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 17724432511799132703981079375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify11239_0) (ticket_bound (by decide) verify11239_1) (ticket_bound (by decide) verify11239_2) (ticket_bound (by decide) verify11239_3) (ticket_bound (by decide) verify11239_4) (ticket_bound (by decide) verify11239_5) (ticket_bound (by decide) verify11239_6) (ticket_bound (by decide) verify11239_7) (ticket_bound (by decide) verify11239_8) (ticket_bound (by decide) verify11239_9) (ticket_bound (by decide) verify11239_10) (ticket_bound (by decide) verify11239_11) (ticket_bound (by decide) verify11239_12) (ticket_bound (by decide) verify11239_13) (ticket_bound (by decide) verify11239_14) (ticket_bound (by decide) verify11239_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front11239_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 247990906800000 := by apply early_test; decide +kernel

theorem front11239_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 178043289645000 := by apply early_test; decide +kernel

theorem front11239_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 43589556010000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 43589556010000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 141835256545000 := by apply early_test; decide +kernel

theorem front11239_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 34386913965000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 34386913965000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 27384794335000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 27384794335000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 4686235045000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 4686235045000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 119387793582500 := by apply early_test; decide +kernel

theorem front11239_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 27647672797500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 27647672797500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 21857227897500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 21857227897500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 3650217942500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 3650217942500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 20257160692500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 20257160692500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 3374557057500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 3374557057500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 2656421437500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 2656421437500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 342287322500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 342287322500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front11239_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 246427791480000 := by apply early_test; decide +kernel

theorem front11239_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 241977655920000 := by apply early_test; decide +kernel

theorem early11239 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 877090291075000 := by
  have t := stage_sum front11239_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front11239_1_0_any (front11239_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front11239_2_0_any (front11239_2_1_any none) (front11239_2_2_any none) (front11239_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front11239_3_0_any (front11239_3_1_any none) (front11239_3_2_any none) (front11239_3_3_any none) (front11239_3_4_any none) (front11239_3_5_any none) (front11239_3_6_any none) (front11239_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11239 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17724432511799132703981079375 ⟨2,1,4,3⟩ none none none :=
  strict_of early11239 (by decide +kernel)
theorem dead11239 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨2,1,4,3⟩ none none none :=
  certified good11239 later11239 strict11239

theorem early11907 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 875527175755000 := by
  have t := stage_sum front11239_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front11239_1_0_any (front11239_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front11239_2_0_any (front11239_2_1_any none) (front11239_2_2_any none) (front11239_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front11239_3_0_any (front11239_3_1_any none) (front11239_3_2_any none) (front11239_3_3_any none) (front11239_3_4_any none) (front11239_3_5_any none) (front11239_3_6_any none) (front11239_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict11907 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17724432511799132703981079375 ⟨1,2,4,3⟩ none none none :=
  strict_of early11907 (by decide +kernel)
theorem dead11907 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨1,2,4,3⟩ none none none :=
  certified good11239 later11239 strict11907

theorem early13493 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 871077040195000 := by
  have t := stage_sum front11239_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front11239_1_0_any (front11239_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front11239_2_0_any (front11239_2_1_any none) (front11239_2_2_any none) (front11239_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ (weightAt ⟨79515,80280,74404,85500⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front11239_3_0_any (front11239_3_1_any none) (front11239_3_2_any none) (front11239_3_3_any none) (front11239_3_4_any none) (front11239_3_5_any none) (front11239_3_6_any none) (front11239_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict13493 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨79515,80280,74404,85500⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 17724432511799132703981079375 ⟨2,2,4,2⟩ none none none :=
  strict_of early13493 (by decide +kernel)
theorem dead13493 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨1,2,3,4⟩ ⟨2,2,4,2⟩ none none none :=
  certified good11239 later11239 strict13493

end NDCSGeneral.Q3.Eleven
