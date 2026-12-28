import NDCSGeneral.Q3.EmptyCapacity
import NDCSGeneral.Q3.TestB520
import NDCSGeneral.Q3.TestD060
import NDCSGeneral.Q3.TestC226
import NDCSGeneral.Q3.TestC335
import NDCSGeneral.Q3.TestC445
import NDCSGeneral.Q3.TestC555
import NDCSGeneral.Q3.TestA220
import NDCSGeneral.Q3.TestB220
import NDCSGeneral.Q3.TestA230
import NDCSGeneral.Q3.TestB320
import NDCSGeneral.Q3.TestA240
import NDCSGeneral.Q3.TestB420
import NDCSGeneral.Q3.TestA250
import NDCSGeneral.Q3.TestA330
import NDCSGeneral.Q3.TestB330
import NDCSGeneral.Q3.TestA340
import NDCSGeneral.Q3.TestB430
import NDCSGeneral.Q3.TestA440
import NDCSGeneral.Q3.TestB440

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxRecDepth 35000
set_option maxHeartbeats 12000000

theorem provedB520 : BoundCost 5 (.twin 1 false) 4100 :=
  price_ok (m := 14) (B := [7, 11, 13, 17, 19]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB520

theorem provedD060 : BoundCost 0 (.wide) 3718 :=
  price_ok (m := 0) (B := []) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedD060

theorem provedC226 : BoundCost 2 (.solo 1 5) 3666 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedC226

theorem provedC335 : BoundCost 3 (.solo 2 4) 3678 :=
  price_ok (m := 8) (B := [7, 11, 13]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedC335

theorem provedC445 : BoundCost 4 (.solo 3 4) 3538 :=
  price_ok (m := 12) (B := [7, 11, 13, 17]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedC445

theorem provedC555 : BoundCost 5 (.solo 4 4) 3476 :=
  price_ok (m := 14) (B := [7, 11, 13, 17, 19]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedC555

theorem provedA220 : BoundCost 2 (.twin 1 true) 4239 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA220

theorem provedB220 : BoundCost 2 (.twin 1 false) 2857 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB220

theorem provedA230 : BoundCost 2 (.twin 2 true) 3558 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA230

theorem provedB320 : BoundCost 3 (.twin 1 false) 3443 :=
  price_ok (m := 8) (B := [7, 11, 13]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB320

theorem provedA240 : BoundCost 2 (.twin 3 true) 3151 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA240

theorem provedB420 : BoundCost 4 (.twin 1 false) 3835 :=
  price_ok (m := 12) (B := [7, 11, 13, 17]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB420

theorem provedA250 : BoundCost 2 (.twin 4 true) 2932 :=
  price_ok (m := 6) (B := [7, 11]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA250

theorem provedA330 : BoundCost 3 (.twin 2 true) 4395 :=
  price_ok (m := 8) (B := [7, 11, 13]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA330

theorem provedB330 : BoundCost 3 (.twin 2 false) 2628 :=
  price_ok (m := 8) (B := [7, 11, 13]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB330

theorem provedA340 : BoundCost 3 (.twin 3 true) 3879 :=
  price_ok (m := 8) (B := [7, 11, 13]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA340

theorem provedB430 : BoundCost 4 (.twin 2 false) 2899 :=
  price_ok (m := 12) (B := [7, 11, 13, 17]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB430

theorem provedA440 : BoundCost 4 (.twin 3 true) 4328 :=
  price_ok (m := 12) (B := [7, 11, 13, 17]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedA440

theorem provedB440 : BoundCost 4 (.twin 3 false) 2354 :=
  price_ok (m := 12) (B := [7, 11, 13, 17]) (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) checkedB440

end NDCSGeneral.Q3.Twelve
