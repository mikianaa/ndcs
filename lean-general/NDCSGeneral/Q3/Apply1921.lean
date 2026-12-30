import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1921

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1921 : good (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1921 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 9450893270702605482300317500 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1921_0) (ticket_bound (by decide) verify1921_1) (ticket_bound (by decide) verify1921_2) (ticket_bound (by decide) verify1921_3) (ticket_bound (by decide) verify1921_4) (ticket_bound (by decide) verify1921_5) (ticket_bound (by decide) verify1921_6) (ticket_bound (by decide) verify1921_7) (ticket_bound (by decide) verify1921_8) (ticket_bound (by decide) verify1921_9) (ticket_bound (by decide) verify1921_10) (ticket_bound (by decide) verify1921_11) (ticket_bound (by decide) verify1921_12) (ticket_bound (by decide) verify1921_13) (ticket_bound (by decide) verify1921_14) (ticket_bound (by decide) verify1921_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1921_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 133922923680000 := by apply early_test; decide +kernel

theorem front1921_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 93145786045000 := by apply early_test; decide +kernel

theorem front1921_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 22730553885000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 22730553885000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 74194054635000 := by apply early_test; decide +kernel

theorem front1921_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 18346790235000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 18346790235000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 14724297805000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 14724297805000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2455102515000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2455102515000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 63142815422500 := by apply early_test; decide +kernel

theorem front1921_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 14560926637500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 14560926637500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 11837910487500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 11837910487500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1912581292500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1912581292500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 10971775322500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 10971775322500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1768163497500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1768163497500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1444288507500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1444288507500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 179567752500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 179567752500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1921_0_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,1,3,3⟩) [] [] ≤ 132575840280000 := by apply early_test; decide +kernel

theorem front1921_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 132552502680000 := by apply early_test; decide +kernel

theorem front1921_0_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,3,3⟩) [] [] ≤ 128698669320000 := by apply early_test; decide +kernel

theorem front1921_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 127960379040000 := by apply early_test; decide +kernel

theorem front1921_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 127949771040000 := by apply early_test; decide +kernel

theorem early1921 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 465337537720000 := by
  have t := stage_sum front1921_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1921 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨3,3,1,3⟩ none none none :=
  strict_of early1921 (by decide +kernel)
theorem dead1921 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨3,3,1,3⟩ none none none :=
  certified good1921 later1921 strict1921

theorem early2976 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,1,3,3⟩ none none none ≤ 463990454320000 := by
  have t := stage_sum front1921_0_0_3133 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2976 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨3,1,3,3⟩ none none none :=
  strict_of early2976 (by decide +kernel)
theorem dead2976 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨3,1,3,3⟩ none none none :=
  certified good1921 later1921 strict2976

theorem early2997 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 463967116720000 := by
  have t := stage_sum front1921_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict2997 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨1,3,3,3⟩ none none none :=
  strict_of early2997 (by decide +kernel)
theorem dead2997 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨1,3,3,3⟩ none none none :=
  certified good1921 later1921 strict2997

theorem early6082 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,3,3⟩ none none none ≤ 460113283360000 := by
  have t := stage_sum front1921_0_0_2233 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6082 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨2,2,3,3⟩ none none none :=
  strict_of early6082 (by decide +kernel)
theorem dead6082 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨2,2,3,3⟩ none none none :=
  certified good1921 later1921 strict6082

theorem early6744 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 459374993080000 := by
  have t := stage_sum front1921_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6744 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨3,2,2,3⟩ none none none :=
  strict_of early6744 (by decide +kernel)
theorem dead6744 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨3,2,2,3⟩ none none none :=
  certified good1921 later1921 strict6744

theorem early6750 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 459364385080000 := by
  have t := stage_sum front1921_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1921_1_0_any (front1921_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1921_2_0_any (front1921_2_1_any none) (front1921_2_2_any none) (front1921_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ (weightAt ⟨44215,44175,36153,45000⟩ (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1921_3_0_any (front1921_3_1_any none) (front1921_3_2_any none) (front1921_3_3_any none) (front1921_3_4_any none) (front1921_3_5_any none) (front1921_3_6_any none) (front1921_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6750 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨44215,44175,36153,45000⟩ (four ⟨40,40,30,30⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 9450893270702605482300317500 ⟨2,3,2,3⟩ none none none :=
  strict_of early6750 (by decide +kernel)
theorem dead6750 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,3,1,3⟩ ⟨2,3,2,3⟩ none none none :=
  certified good1921 later1921 strict6750

end NDCSGeneral.Q3.Eleven
