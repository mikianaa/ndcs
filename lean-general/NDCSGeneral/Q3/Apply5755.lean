import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes5755

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good5755 : good (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later5755 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 42986998527314198318821538611875 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify5755_0) (Factor.receipt_bound (by decide) verify5755_1) (Factor.receipt_bound (by decide) verify5755_2) (Factor.receipt_bound (by decide) verify5755_3) (Factor.receipt_bound (by decide) verify5755_4) (Factor.receipt_bound (by decide) verify5755_5) (Factor.receipt_bound (by decide) verify5755_6) (Factor.receipt_bound (by decide) verify5755_7) (Factor.receipt_bound (by decide) verify5755_8) (Factor.receipt_bound (by decide) verify5755_9) (Factor.receipt_bound (by decide) verify5755_10) (Factor.receipt_bound (by decide) verify5755_11) (Factor.receipt_bound (by decide) verify5755_12) (Factor.receipt_bound (by decide) verify5755_13) (Factor.receipt_bound (by decide) verify5755_14) (Factor.receipt_bound (by decide) verify5755_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front5755_0_0_1234 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,3,4⟩) [] [] ≤ 605515214664360000 := by apply early_test; decide +kernel

theorem front5755_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 429642336047340000 := by apply early_test; decide +kernel

theorem front5755_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 104840142102670000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 104840142102670000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 342250183606520000 := by apply early_test; decide +kernel

theorem front5755_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 82252146349065000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 82252146349065000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 66782022517155000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 66782022517155000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 11372458641885000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 11372458641885000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 287623719514650000 := by apply early_test; decide +kernel

theorem front5755_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 66251267314207500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 66251267314207500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 53691219154200000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 53691219154200000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 8859896870272500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 8859896870272500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 49762864888485000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 49762864888485000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 8190928714867500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 8190928714867500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 6550967965620000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 6550967965620000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 832279005412500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 832279005412500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front5755_0_0_2134 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,3,4⟩) [] [] ≤ 589868304447240000 := by apply early_test; decide +kernel

theorem front5755_0_0_2224 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,2,4⟩) [] [] ≤ 583194610678680000 := by apply early_test; decide +kernel

theorem early5755 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,3,4⟩ none none none ≤ 2124417647356710000 := by
  have t := stage_sum front5755_0_0_1234 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5755_1_0_any (front5755_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5755_2_0_any (front5755_2_1_any none) (front5755_2_2_any none) (front5755_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5755_3_0_any (front5755_3_1_any none) (front5755_3_2_any none) (front5755_3_3_any none) (front5755_3_4_any none) (front5755_3_5_any none) (front5755_3_6_any none) (front5755_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5755 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 42986998527314198318821538611875 ⟨1,2,3,4⟩ none none none :=
  strict_of early5755 (by decide +kernel)
theorem dead5755 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨1,2,3,4⟩ none none none :=
  certified good5755 later5755 strict5755

theorem early8687 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,3,4⟩ none none none ≤ 2108770737139590000 := by
  have t := stage_sum front5755_0_0_2134 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5755_1_0_any (front5755_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5755_2_0_any (front5755_2_1_any none) (front5755_2_2_any none) (front5755_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5755_3_0_any (front5755_3_1_any none) (front5755_3_2_any none) (front5755_3_3_any none) (front5755_3_4_any none) (front5755_3_5_any none) (front5755_3_6_any none) (front5755_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8687 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 42986998527314198318821538611875 ⟨2,1,3,4⟩ none none none :=
  strict_of early8687 (by decide +kernel)
theorem dead8687 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨2,1,3,4⟩ none none none :=
  certified good5755 later5755 strict8687

theorem early9862 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,2,4⟩ none none none ≤ 2102097043371030000 := by
  have t := stage_sum front5755_0_0_2224 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front5755_1_0_any (front5755_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front5755_2_0_any (front5755_2_1_any none) (front5755_2_2_any none) (front5755_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ (weightAt ⟨201401100,190888425,166194756,220675000⟩ (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front5755_3_0_any (front5755_3_1_any none) (front5755_3_2_any none) (front5755_3_3_any none) (front5755_3_4_any none) (front5755_3_5_any none) (front5755_3_6_any none) (front5755_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict9862 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨201401100,190888425,166194756,220675000⟩ (four ⟨39,33,30,40⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 42986998527314198318821538611875 ⟨2,2,2,4⟩ none none none :=
  strict_of early9862 (by decide +kernel)
theorem dead9862 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,2,2⟩ ⟨2,2,2,4⟩ none none none :=
  certified good5755 later5755 strict9862

end NDCSGeneral.Q3.Eleven
