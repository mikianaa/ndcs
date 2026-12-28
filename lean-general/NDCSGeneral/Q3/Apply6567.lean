import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.FactorBound
import NDCSGeneral.Q3.Boxes6567

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good6567 : good (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later6567 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 192220084533728803824173462500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (Factor.receipt_bound (by decide) verify6567_0) (Factor.receipt_bound (by decide) verify6567_1) (Factor.receipt_bound (by decide) verify6567_2) (Factor.receipt_bound (by decide) verify6567_3) (Factor.receipt_bound (by decide) verify6567_4) (Factor.receipt_bound (by decide) verify6567_5) (Factor.receipt_bound (by decide) verify6567_6) (Factor.receipt_bound (by decide) verify6567_7) (Factor.receipt_bound (by decide) verify6567_8) (Factor.receipt_bound (by decide) verify6567_9) (Factor.receipt_bound (by decide) verify6567_10) (Factor.receipt_bound (by decide) verify6567_11) (Factor.receipt_bound (by decide) verify6567_12) (Factor.receipt_bound (by decide) verify6567_13) (Factor.receipt_bound (by decide) verify6567_14) (Factor.receipt_bound (by decide) verify6567_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front6567_0_0_2143 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,1,4,3⟩) [] [] ≤ 2661429981600000 := by apply early_test; decide +kernel

theorem front6567_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 1921450364340000 := by apply early_test; decide +kernel

theorem front6567_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 476417702410000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 476417702410000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 1529840387170000 := by apply early_test; decide +kernel

theorem front6567_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 374213285485000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 374213285485000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 296015536285000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 296015536285000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 51576377265000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 51576377265000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 1285565898960000 := by apply early_test; decide +kernel

theorem front6567_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 301292027105000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 301292027105000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 238198704005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 238198704005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 40175377190000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 40175377190000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 220786025400000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 220786025400000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 37141472645000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 37141472645000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 29246560745000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 29246560745000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 3768522650000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 3768522650000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front6567_0_0_1243 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,2,4,3⟩) [] [] ≤ 2645196187920000 := by apply early_test; decide +kernel

theorem front6567_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 2607531157920000 := by apply early_test; decide +kernel

theorem early6567 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,1,4,3⟩ none none none ≤ 9467118223255000 := by
  have t := stage_sum front6567_0_0_2143 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6567_1_0_any (front6567_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6567_2_0_any (front6567_2_1_any none) (front6567_2_2_any none) (front6567_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6567_3_0_any (front6567_3_1_any none) (front6567_3_2_any none) (front6567_3_3_any none) (front6567_3_4_any none) (front6567_3_5_any none) (front6567_3_6_any none) (front6567_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6567 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 192220084533728803824173462500 ⟨2,1,4,3⟩ none none none :=
  strict_of early6567 (by decide +kernel)
theorem dead6567 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨2,1,4,3⟩ none none none :=
  certified good6567 later6567 strict6567

theorem early7267 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,2,4,3⟩ none none none ≤ 9450884429575000 := by
  have t := stage_sum front6567_0_0_1243 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6567_1_0_any (front6567_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6567_2_0_any (front6567_2_1_any none) (front6567_2_2_any none) (front6567_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6567_3_0_any (front6567_3_1_any none) (front6567_3_2_any none) (front6567_3_3_any none) (front6567_3_4_any none) (front6567_3_5_any none) (front6567_3_6_any none) (front6567_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7267 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 192220084533728803824173462500 ⟨1,2,4,3⟩ none none none :=
  strict_of early7267 (by decide +kernel)
theorem dead7267 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨1,2,4,3⟩ none none none :=
  certified good6567 later6567 strict7267

theorem early8805 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 9413219399575000 := by
  have t := stage_sum front6567_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front6567_1_0_any (front6567_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front6567_2_0_any (front6567_2_1_any none) (front6567_2_2_any none) (front6567_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ (weightAt ⟨861175,870144,801040,912000⟩ (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front6567_3_0_any (front6567_3_1_any none) (front6567_3_2_any none) (front6567_3_3_any none) (front6567_3_4_any none) (front6567_3_5_any none) (front6567_3_6_any none) (front6567_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict8805 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨861175,870144,801040,912000⟩ (four ⟨34,35,40,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 192220084533728803824173462500 ⟨2,2,4,2⟩ none none none :=
  strict_of early8805 (by decide +kernel)
theorem dead8805 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨4,3,2,1⟩ ⟨2,2,4,2⟩ none none none :=
  certified good6567 later6567 strict8805

end NDCSGeneral.Q3.Eleven
