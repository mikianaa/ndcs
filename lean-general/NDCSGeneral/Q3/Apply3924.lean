import NDCSGeneral.Q3.StageSum
import NDCSGeneral.Q3.Boxes3924

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem good3924 : good (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) := by
  unfold good
  simp only [List.mem_cons,List.not_mem_nil,or_false,first]
  rintro e (rfl|rfl|rfl|rfl) p (rfl|rfl|rfl|rfl) <;> decide +kernel

theorem later3924 : sumPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ≤ 8260848418880647563069469553750 := by
  rw [sum16]
  have t := bound4 (due ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) (ticket_bound (by decide) verify3924_0) (ticket_bound (by decide) verify3924_1) (ticket_bound (by decide) verify3924_2) (ticket_bound (by decide) verify3924_3) (ticket_bound (by decide) verify3924_4) (ticket_bound (by decide) verify3924_5) (ticket_bound (by decide) verify3924_6) (ticket_bound (by decide) verify3924_7) (ticket_bound (by decide) verify3924_8) (ticket_bound (by decide) verify3924_9) (ticket_bound (by decide) verify3924_10) (ticket_bound (by decide) verify3924_11) (ticket_bound (by decide) verify3924_12) (ticket_bound (by decide) verify3924_13) (ticket_bound (by decide) verify3924_14) (ticket_bound (by decide) verify3924_15)
  exact Nat.le_trans t (by decide +kernel)
theorem front3924_0_0_3331 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,3,3,1⟩) [] [] ≤ 113510180401800000 := by apply early_test; decide +kernel

theorem front3924_1_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [] [13] ≤ 82112467496280000 := by apply early_test; decide +kernel

theorem front3924_1_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 a [13] [] ≤ 20658904947005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none [13] [] ≤ 20658904947005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_2_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [] [17, 13] ≤ 65632651925300000 := by apply early_test; decide +kernel

theorem front3924_2_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [13] [17] ≤ 16263182493240000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [13] [17] ≤ 16263182493240000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_2_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17] [13] ≤ 12797920539930000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17] [13] ≤ 12797920539930000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_2_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 a [17, 13] [] ≤ 2228206938970000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none [17, 13] [] ≤ 2228206938970000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_0_any : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [] [19, 17, 13] ≤ 55107795686645000 := by apply early_test; decide +kernel

theorem front3924_3_1_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [13] [19, 17] ≤ 13084044641235000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [13] [19, 17] ≤ 13084044641235000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_2_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17] [19, 13] ≤ 10298896984785000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17] [19, 13] ≤ 10298896984785000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_3_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [17, 13] [19] ≤ 1735222113005000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [17, 13] [19] ≤ 1735222113005000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_4_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19] [17, 13] ≤ 9546078129495000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19] [17, 13] ≤ 9546078129495000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_5_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 13] [17] ≤ 1604151116595000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 13] [17] ≤ 1604151116595000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_6_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17] [13] ≤ 1265070721305000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17] [13] ≤ 1265070721305000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_3_7_any (a : Option Vec) : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 a [19, 17, 13] [] ≤ 162370156085000 := by
  have e : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none [19, 17, 13] [] ≤ 162370156085000 := by apply early_test; decide +kernel
  cases a <;> exact e

theorem front3924_0_0_2332 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,3,3,2⟩) [] [] ≤ 111552169021800000 := by apply early_test; decide +kernel

theorem front3924_0_0_2242 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨2,2,4,2⟩) [] [] ≤ 111072923661960000 := by apply early_test; decide +kernel

theorem front3924_0_0_3232 : quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [17, 19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 13 (some ⟨3,2,3,2⟩) [] [] ≤ 110126775164640000 := by apply early_test; decide +kernel

theorem early3924 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,3,3,1⟩ none none none ≤ 406007144291675000 := by
  have t := stage_sum front3924_0_0_3331 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3924_1_0_any (front3924_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3924_2_0_any (front3924_2_1_any none) (front3924_2_2_any none) (front3924_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3924_3_0_any (front3924_3_1_any none) (front3924_3_2_any none) (front3924_3_3_any none) (front3924_3_4_any none) (front3924_3_5_any none) (front3924_3_6_any none) (front3924_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict3924 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8260848418880647563069469553750 ⟨3,3,3,1⟩ none none none :=
  strict_of early3924 (by decide +kernel)
theorem dead3924 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,3,3,1⟩ none none none :=
  certified good3924 later3924 strict3924

theorem early5728 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,3,3,2⟩ none none none ≤ 404049132911675000 := by
  have t := stage_sum front3924_0_0_2332 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3924_1_0_any (front3924_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3924_2_0_any (front3924_2_1_any none) (front3924_2_2_any none) (front3924_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3924_3_0_any (front3924_3_1_any none) (front3924_3_2_any none) (front3924_3_3_any none) (front3924_3_4_any none) (front3924_3_5_any none) (front3924_3_6_any none) (front3924_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict5728 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8260848418880647563069469553750 ⟨2,3,3,2⟩ none none none :=
  strict_of early5728 (by decide +kernel)
theorem dead5728 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨2,3,3,2⟩ none none none :=
  certified good3924 later3924 strict5728

theorem early6200 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨2,2,4,2⟩ none none none ≤ 403569887551835000 := by
  have t := stage_sum front3924_0_0_2242 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3924_1_0_any (front3924_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3924_2_0_any (front3924_2_1_any none) (front3924_2_2_any none) (front3924_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3924_3_0_any (front3924_3_1_any none) (front3924_3_2_any none) (front3924_3_3_any none) (front3924_3_4_any none) (front3924_3_5_any none) (front3924_3_6_any none) (front3924_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict6200 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8260848418880647563069469553750 ⟨2,2,4,2⟩ none none none :=
  strict_of early6200 (by decide +kernel)
theorem dead6200 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨2,2,4,2⟩ none none none :=
  certified good3924 later3924 strict6200

theorem early7141 : frontPrice ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) ⟨3,2,3,2⟩ none none none ≤ 402623739054515000 := by
  have t := stage_sum front3924_0_0_3232 (bound1 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [19, 23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 17 none) front3924_1_0_any (front3924_1_1_any none)) (bound2 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) [23]) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 19 none) front3924_2_0_any (front3924_2_1_any none) (front3924_2_2_any none) (front3924_2_3_any none)) (bound3 (quoteEarly ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ (weightAt ⟨40998150,35671491,34281407,37350000⟩ (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) []) (schedule (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩)) 23 none) front3924_3_0_any (front3924_3_1_any none) (front3924_3_2_any none) (front3924_3_3_any none) (front3924_3_4_any none) (front3924_3_5_any none) (front3924_3_6_any none) (front3924_3_7_any none))
  exact Nat.le_trans t (by decide +kernel)
theorem strict7141 : Strict ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨40998150,35671491,34281407,37350000⟩ (four ⟨47,30,40,24⟩ ⟨50,50,50,50⟩ ⟨60,60,60,60⟩ ⟨60,60,60,60⟩) 8260848418880647563069469553750 ⟨3,2,3,2⟩ none none none :=
  strict_of early7141 (by decide +kernel)
theorem dead7141 : Dead ⟨2,4,6,6⟩ ⟨1,1,3,5⟩ ⟨5,3,1,1⟩ ⟨3,2,3,2⟩ none none none :=
  certified good3924 later3924 strict7141

end NDCSGeneral.Q3.Eleven
