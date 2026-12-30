import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes1585

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good1585 : good (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later1585 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 957440635967056670997276454375 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify1585_0) (ticket_bound (by decide) verify1585_1) (ticket_bound (by decide) verify1585_2) (ticket_bound (by decide) verify1585_3) (ticket_bound (by decide) verify1585_4) (ticket_bound (by decide) verify1585_5) (ticket_bound (by decide) verify1585_6) (ticket_bound (by decide) verify1585_7) (ticket_bound (by decide) verify1585_8) (ticket_bound (by decide) verify1585_9) (ticket_bound (by decide) verify1585_10) (ticket_bound (by decide) verify1585_11) (ticket_bound (by decide) verify1585_12) (ticket_bound (by decide) verify1585_13) (ticket_bound (by decide) verify1585_14) (ticket_bound (by decide) verify1585_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front1585_0_0_3313 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,1,3⟩) [] [] ≤ 13953033051360000 := by apply early_test; decide +kernel

theorem front1585_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 9448999234545000 := by apply early_test; decide +kernel

theorem front1585_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 2304718300495000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 2304718300495000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 7485032172975000 := by apply early_test; decide +kernel

theorem front1585_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 1823372802645000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 1823372802645000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 1491698855585000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 1491698855585000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 250060345955000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 250060345955000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 6381943714607500 := by apply early_test; decide +kernel

theorem front1585_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 1456591067232500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 1456591067232500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 1200488421612500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 1200488421612500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 194815353847500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 194815353847500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 1112741430107500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 1112741430107500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 180105921732500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 180105921732500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 147524523552500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 147524523552500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 18302168467500 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 18302168467500 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front1585_0_0_3412 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,4,1,2⟩) [] [] ≤ 13903923182760000 := by apply early_test; decide +kernel

theorem front1585_0_0_1333 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨1,3,3,3⟩) [] [] ≤ 13770005669160000 := by apply early_test; decide +kernel

theorem front1585_0_0_3133 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,1,3,3⟩) [] [] ≤ 13768237845960000 := by apply early_test; decide +kernel

theorem front1585_0_0_2233 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,3,3⟩) [] [] ≤ 13409960442840000 := by apply early_test; decide +kernel

theorem front1585_0_0_2323 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,2,3⟩) [] [] ≤ 13342801910880000 := by apply early_test; decide +kernel

theorem front1585_0_0_3223 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,2,3⟩) [] [] ≤ 13341998354880000 := by apply early_test; decide +kernel

theorem early1585 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,1,3⟩ none none none ≤ 47449427364720000 := by
  have t := stage_sum front1585_0_0_3313 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1585 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨3,3,1,3⟩ none none none :=
  strict_of early1585 (by decide +kernel)
theorem dead1585 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,3,1,3⟩ none none none :=
  certified good1585 later1585 strict1585

theorem early1965 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,4,1,2⟩ none none none ≤ 47400317496120000 := by
  have t := stage_sum front1585_0_0_3412 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict1965 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨3,4,1,2⟩ none none none :=
  strict_of early1965 (by decide +kernel)
theorem dead1965 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,4,1,2⟩ none none none :=
  certified good1585 later1585 strict1965

theorem early3018 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨1,3,3,3⟩ none none none ≤ 47266399982520000 := by
  have t := stage_sum front1585_0_0_1333 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3018 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨1,3,3,3⟩ none none none :=
  strict_of early3018 (by decide +kernel)
theorem dead3018 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨1,3,3,3⟩ none none none :=
  certified good1585 later1585 strict3018

theorem early3025 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,1,3,3⟩ none none none ≤ 47264632159320000 := by
  have t := stage_sum front1585_0_0_3133 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3025 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨3,1,3,3⟩ none none none :=
  strict_of early3025 (by decide +kernel)
theorem dead3025 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,1,3,3⟩ none none none :=
  certified good1585 later1585 strict3025

theorem early5836 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,3,3⟩ none none none ≤ 46906354756200000 := by
  have t := stage_sum front1585_0_0_2233 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5836 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨2,2,3,3⟩ none none none :=
  strict_of early5836 (by decide +kernel)
theorem dead5836 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2,2,3,3⟩ none none none :=
  certified good1585 later1585 strict5836

theorem early6419 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,2,3⟩ none none none ≤ 46839196224240000 := by
  have t := stage_sum front1585_0_0_2323 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6419 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨2,3,2,3⟩ none none none :=
  strict_of early6419 (by decide +kernel)
theorem dead6419 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨2,3,2,3⟩ none none none :=
  certified good1585 later1585 strict6419

theorem early6425 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,2,3⟩ none none none ≤ 46838392668240000 := by
  have t := stage_sum front1585_0_0_3223 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front1585_1_0_any (front1585_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front1585_2_0_any (front1585_2_1_any none) (front1585_2_2_any none) (front1585_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ (weightAt ⟨4492985,4496015,3653271,4500000⟩ (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front1585_3_0_any (front1585_3_1_any none) (front1585_3_2_any none) (front1585_3_3_any none) (front1585_3_4_any none) (front1585_3_5_any none) (front1585_3_6_any none) (front1585_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6425 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨4492985,4496015,3653271,4500000⟩ (four ⟨40,40,30,29⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 957440635967056670997276454375 ⟨3,2,2,3⟩ none none none :=
  strict_of early6425 (by decide +kernel)
theorem dead6425 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨3,5,1,1⟩ ⟨3,2,2,3⟩ none none none :=
  certified good1585 later1585 strict6425

end NDCSGeneral.Q3.Eleven
