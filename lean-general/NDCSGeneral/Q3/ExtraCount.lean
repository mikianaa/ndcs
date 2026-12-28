import NDCSGeneral.Q3.ExtraList0
import NDCSGeneral.Q3.ExtraList1
import NDCSGeneral.Q3.ExtraList2

namespace NDCSGeneral.Q3.Thirteen
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
def added := (((((certs0_0 ++ certs0_1) ++ (certs0_2 ++ certs0_3)) ++ ((certs0_4 ++ certs0_5) ++ (certs0_6 ++ certs0_7))) ++ (((certs0_8 ++ certs0_9) ++ (certs0_10 ++ certs0_11)) ++ ((certs0_12 ++ certs0_13) ++ (certs0_14 ++ (certs0_15 ++ certs0_16))))) ++ ((((certs1_0 ++ certs1_1) ++ (certs1_2 ++ certs1_3)) ++ ((certs1_4 ++ certs1_5) ++ (certs1_6 ++ (certs1_7 ++ certs1_8)))) ++ (((certs1_9 ++ certs1_10) ++ (certs1_11 ++ certs1_12)) ++ ((certs1_13 ++ certs1_14) ++ (certs1_15 ++ (certs1_16 ++ certs2_0))))))
theorem all_present : added.all inside := by
  simp only [added,List.all_append,in_certs0_0,in_certs0_1,in_certs0_2,in_certs0_3,in_certs0_4,in_certs0_5,in_certs0_6,in_certs0_7,in_certs0_8,in_certs0_9,in_certs0_10,in_certs0_11,in_certs0_12,in_certs0_13,in_certs0_14,in_certs0_15,in_certs0_16,in_certs1_0,in_certs1_1,in_certs1_2,in_certs1_3,in_certs1_4,in_certs1_5,in_certs1_6,in_certs1_7,in_certs1_8,in_certs1_9,in_certs1_10,in_certs1_11,in_certs1_12,in_certs1_13,in_certs1_14,in_certs1_15,in_certs1_16,in_certs2_0]
  <;> rfl

theorem range_count : added.length = 699 ∧
    (added.map (fun x => volume x.d)).sum = 613842 ∧
    increasing 0 added := by decide +kernel

theorem distinct_ranges : added.Nodup := (no_repeats range_count.2.2).1
theorem actual_ranges : ∀ x ∈ added, x ∈ poolAt x.u (row2466 x.u) :=
  fun x m => inside_ok (List.all_eq_true.mp all_present x m)

end NDCSGeneral.Q3.Thirteen
