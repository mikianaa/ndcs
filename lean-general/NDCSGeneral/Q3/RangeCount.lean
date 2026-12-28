import NDCSGeneral.Q3.RangeList0
import NDCSGeneral.Q3.RangeList1
import NDCSGeneral.Q3.RangeList2
import NDCSGeneral.Q3.RangeList3
import NDCSGeneral.Q3.RangeList4
import NDCSGeneral.Q3.RangeList5
import NDCSGeneral.Q3.RangeList6
import NDCSGeneral.Q3.RangeList7
import NDCSGeneral.Q3.RangeList8
import NDCSGeneral.Q3.RangeList9
import NDCSGeneral.Q3.RangeList10
import NDCSGeneral.Q3.RangeList11

namespace NDCSGeneral.Q3.Twelve
open Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
def resolved := (((((((range0_0 ++ (range0_1 ++ range0_2)) ++ (range0_3 ++ (range0_4 ++ range0_5))) ++ ((range0_6 ++ (range0_7 ++ range0_8)) ++ (range0_9 ++ (range0_10 ++ range0_11)))) ++ (((range0_12 ++ (range0_13 ++ range0_14)) ++ (range0_15 ++ (range0_16 ++ range0_17))) ++ ((range1_0 ++ (range1_1 ++ range1_2)) ++ ((range1_3 ++ range1_4) ++ (range1_5 ++ range1_6))))) ++ ((((range1_7 ++ (range1_8 ++ range1_9)) ++ (range1_10 ++ (range1_11 ++ range1_12))) ++ ((range1_13 ++ (range1_14 ++ range1_15)) ++ ((range1_16 ++ range1_17) ++ (range2_0 ++ range2_1)))) ++ (((range2_2 ++ (range2_3 ++ range2_4)) ++ (range2_5 ++ (range2_6 ++ range2_7))) ++ ((range2_8 ++ (range2_9 ++ range2_10)) ++ ((range2_11 ++ range2_12) ++ (range2_13 ++ range2_14)))))) ++ (((((range2_15 ++ (range2_16 ++ range2_17)) ++ (range3_0 ++ (range3_1 ++ range3_2))) ++ ((range3_3 ++ (range3_4 ++ range3_5)) ++ (range3_6 ++ (range3_7 ++ range3_8)))) ++ (((range3_9 ++ (range3_10 ++ range3_11)) ++ (range3_12 ++ (range3_13 ++ range3_14))) ++ ((range3_15 ++ (range3_16 ++ range3_17)) ++ ((range4_0 ++ range4_1) ++ (range4_2 ++ range4_3))))) ++ ((((range4_4 ++ (range4_5 ++ range4_6)) ++ (range4_7 ++ (range4_8 ++ range4_9))) ++ ((range4_10 ++ (range4_11 ++ range4_12)) ++ ((range4_13 ++ range4_14) ++ (range4_15 ++ range4_16)))) ++ (((range4_17 ++ (range5_0 ++ range5_1)) ++ (range5_2 ++ (range5_3 ++ range5_4))) ++ ((range5_5 ++ (range5_6 ++ range5_7)) ++ ((range5_8 ++ range5_9) ++ (range5_10 ++ range5_11))))))) ++ ((((((range5_12 ++ (range5_13 ++ range5_14)) ++ (range5_15 ++ (range5_16 ++ range5_17))) ++ ((range6_0 ++ (range6_1 ++ range6_2)) ++ (range6_3 ++ (range6_4 ++ range6_5)))) ++ (((range6_6 ++ (range6_7 ++ range6_8)) ++ (range6_9 ++ (range6_10 ++ range6_11))) ++ ((range6_12 ++ (range6_13 ++ range6_14)) ++ ((range6_15 ++ range6_16) ++ (range6_17 ++ range7_0))))) ++ ((((range7_1 ++ (range7_2 ++ range7_3)) ++ (range7_4 ++ (range7_5 ++ range7_6))) ++ ((range7_7 ++ (range7_8 ++ range7_9)) ++ ((range7_10 ++ range7_11) ++ (range7_12 ++ range7_13)))) ++ (((range7_14 ++ (range7_15 ++ range7_16)) ++ (range7_17 ++ (range8_0 ++ range8_1))) ++ ((range8_2 ++ (range8_3 ++ range8_4)) ++ ((range8_5 ++ range8_6) ++ (range8_7 ++ range8_8)))))) ++ (((((range8_9 ++ (range8_10 ++ range8_11)) ++ (range8_12 ++ (range8_13 ++ range8_14))) ++ ((range8_15 ++ (range8_16 ++ range8_17)) ++ (range9_0 ++ (range9_1 ++ range9_2)))) ++ (((range9_3 ++ (range9_4 ++ range9_5)) ++ (range9_6 ++ (range9_7 ++ range9_8))) ++ ((range9_9 ++ (range9_10 ++ range9_11)) ++ ((range9_12 ++ range9_13) ++ (range9_14 ++ range9_15))))) ++ ((((range9_16 ++ (range9_17 ++ range10_0)) ++ (range10_1 ++ (range10_2 ++ range10_3))) ++ ((range10_4 ++ (range10_5 ++ range10_6)) ++ ((range10_7 ++ range10_8) ++ (range10_9 ++ range10_10)))) ++ (((range10_11 ++ (range10_12 ++ range10_13)) ++ (range10_14 ++ (range10_15 ++ range10_16))) ++ ((range10_17 ++ (range11_0 ++ range11_1)) ++ ((range11_2 ++ range11_3) ++ (range11_4 ++ range11_5))))))))
theorem all_present : resolved.all inside := by
  simp only [resolved,List.all_append,in_range0_0,in_range0_1,in_range0_2,in_range0_3,in_range0_4,in_range0_5,in_range0_6,in_range0_7,in_range0_8,in_range0_9,in_range0_10,in_range0_11,in_range0_12,in_range0_13,in_range0_14,in_range0_15,in_range0_16,in_range0_17,in_range1_0,in_range1_1,in_range1_2,in_range1_3,in_range1_4,in_range1_5,in_range1_6,in_range1_7,in_range1_8,in_range1_9,in_range1_10,in_range1_11,in_range1_12,in_range1_13,in_range1_14,in_range1_15,in_range1_16,in_range1_17,in_range2_0,in_range2_1,in_range2_2,in_range2_3,in_range2_4,in_range2_5,in_range2_6,in_range2_7,in_range2_8,in_range2_9,in_range2_10,in_range2_11,in_range2_12,in_range2_13,in_range2_14,in_range2_15,in_range2_16,in_range2_17,in_range3_0,in_range3_1,in_range3_2,in_range3_3,in_range3_4,in_range3_5,in_range3_6,in_range3_7,in_range3_8,in_range3_9,in_range3_10,in_range3_11,in_range3_12,in_range3_13,in_range3_14,in_range3_15,in_range3_16,in_range3_17,in_range4_0,in_range4_1,in_range4_2,in_range4_3,in_range4_4,in_range4_5,in_range4_6,in_range4_7,in_range4_8,in_range4_9,in_range4_10,in_range4_11,in_range4_12,in_range4_13,in_range4_14,in_range4_15,in_range4_16,in_range4_17,in_range5_0,in_range5_1,in_range5_2,in_range5_3,in_range5_4,in_range5_5,in_range5_6,in_range5_7,in_range5_8,in_range5_9,in_range5_10,in_range5_11,in_range5_12,in_range5_13,in_range5_14,in_range5_15,in_range5_16,in_range5_17,in_range6_0,in_range6_1,in_range6_2,in_range6_3,in_range6_4,in_range6_5,in_range6_6,in_range6_7,in_range6_8,in_range6_9,in_range6_10,in_range6_11,in_range6_12,in_range6_13,in_range6_14,in_range6_15,in_range6_16,in_range6_17,in_range7_0,in_range7_1,in_range7_2,in_range7_3,in_range7_4,in_range7_5,in_range7_6,in_range7_7,in_range7_8,in_range7_9,in_range7_10,in_range7_11,in_range7_12,in_range7_13,in_range7_14,in_range7_15,in_range7_16,in_range7_17,in_range8_0,in_range8_1,in_range8_2,in_range8_3,in_range8_4,in_range8_5,in_range8_6,in_range8_7,in_range8_8,in_range8_9,in_range8_10,in_range8_11,in_range8_12,in_range8_13,in_range8_14,in_range8_15,in_range8_16,in_range8_17,in_range9_0,in_range9_1,in_range9_2,in_range9_3,in_range9_4,in_range9_5,in_range9_6,in_range9_7,in_range9_8,in_range9_9,in_range9_10,in_range9_11,in_range9_12,in_range9_13,in_range9_14,in_range9_15,in_range9_16,in_range9_17,in_range10_0,in_range10_1,in_range10_2,in_range10_3,in_range10_4,in_range10_5,in_range10_6,in_range10_7,in_range10_8,in_range10_9,in_range10_10,in_range10_11,in_range10_12,in_range10_13,in_range10_14,in_range10_15,in_range10_16,in_range10_17,in_range11_0,in_range11_1,in_range11_2,in_range11_3,in_range11_4,in_range11_5]
  <;> rfl

theorem range_count : resolved.length = 4069 ∧
    (resolved.map (fun x => volume x.d)).sum = 5566285 ∧
    increasing 0 resolved := by decide +kernel

theorem distinct_ranges : resolved.Nodup := (no_repeats range_count.2.2).1
theorem actual_ranges : ∀ x ∈ resolved, x ∈ poolAt x.u (row2466 x.u) :=
  fun x m => inside_ok (List.all_eq_true.mp all_present x m)

end NDCSGeneral.Q3.Twelve
