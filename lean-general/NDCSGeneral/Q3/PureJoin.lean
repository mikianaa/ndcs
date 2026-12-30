import NDCSGeneral.Q3.PurePart0
import NDCSGeneral.Q3.PurePart1
import NDCSGeneral.Q3.PurePart2
import NDCSGeneral.Q3.PurePart3
import NDCSGeneral.Q3.PurePart4
import NDCSGeneral.Q3.PurePart5
import NDCSGeneral.Q3.PurePart6
import NDCSGeneral.Q3.PurePart7

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
open Tail
def paidTest (mixed : Bool) (r w : Vec) (U : List Nat) (C : Curve) (n : Nat) :=
  testKnots mixed r w U C && decide (n ≤ 262137) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube <
    weight * (weight * total r w + gather mixed r w U (segment 7 n) []))

theorem paidTest_sound {mixed : Bool} {r w : Vec} {U : List Nat} {C : Curve} {n : Nat}
    (h : paidTest mixed r w U C n) : Cheap mixed r := by
  simp only [paidTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ok,le⟩,margin⟩ := h
  obtain ⟨shape,fits,peak⟩ := knots_sound ok
  refine ⟨w,?_⟩
  intro F hf m
  let Y := strip 262144 m
  have a := gather_price (r := r) (w := w) (U := U) hf n le
  obtain ⟨b,c⟩ := grid_total shape
  have eq : scan route seed = meter128 := grid_scan
  rw [eq] at b c
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl,←paid_peak peak hf] at b
  have v : valid plan route := valid_plan _ _
  have lt := gap_algebra b a c (den_pos v) margin
  have z := continuation_price C route Y v (limit_plan m)
  rw [correct_price fits,←paid_peak peak hf,←paid_peak peak hf] at z
  have pos : 0 < den plan Y := den_pos (valid_plan _ _)
  have ex : strip 7 (262137+m) = route++Y := strip_add 7 262137 m
  rw [ex,den_append]
  have nonneg : thin plan (gap r w U F) route 0 1 * den plan Y ≤
      thin plan (gap r w U F) (route++Y) 0 1 := by
    suffices ∀ X j d, thin plan (gap r w U F) X j d * den plan Y ≤
        thin plan (gap r w U F) (X++Y) j d from this route 0 1
    intro X
    induction X with
    | nil => intro j d; simp [thin]
    | cons p X ih =>
      intro j d
      rw [List.cons_append,thin,thin,den_append,Nat.add_mul,Nat.add_mul,Nat.add_mul,
        Nat.mul_assoc,Nat.mul_assoc (2*p-plan p-2)]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ih ..))
        (ih ..)) (Nat.mul_le_mul_left _ (ih ..))
  have k := Nat.mul_lt_mul_of_pos_right lt pos
  rw [Nat.mul_add,Nat.mul_add, Nat.add_mul,Nat.add_mul,Nat.mul_assoc weight
    (thin plan (gap r w U F) route 0 1)] at z
  have d := Nat.mul_le_mul_left weight nonneg
  rw [Nat.add_mul,Nat.mul_assoc weight (total r w * den plan route),
    Nat.mul_assoc (total r w)] at k
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  omega


theorem pool_join (r w : Vec) (U : List Nat) {a b u v : Nat} (le : 7+a+b ≤ 262144)
    (x : gather false r w U (segment 7 a) [] = u)
    (y : gather false r w U (segment (7+a) b) (segment 7 a).reverse = v) :
    gather false r w U (segment 7 (a+b)) [] = u+v := by
  have join (X Y H : Trials) : gather false r w U (X++Y) H =
      gather false r w U X H + gather false r w U Y (X.reverse++H) := by
    induction X generalizing H with
    | nil => simp [gather]
    | cons p X ih =>
      rw [List.cons_append,gather,gather,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
        Nat.add_assoc]
  rw [←strip_segment (by omega),strip_add,strip_segment (by omega),strip_segment le,join,List.append_nil,x,y]

theorem credit3577 : gather false ⟨3,5,7,7⟩ ⟨110,110,90,90⟩ [6980, 4840, 3360, 1980, 1320, 660, 440, 330, 220, 110] (segment 7 600) [] = 49885192260333043309215032503690183524 := by
  have z0 : gather false ⟨3,5,7,7⟩ ⟨110,110,90,90⟩ [6980, 4840, 3360, 1980, 1320, 660, 440, 330, 220, 110] (segment 7 90) [] = 37476387770680394221333974993244233325 := pureCredit0
  have z1 := pool_join _ _ _ (a := 90) (b := 82) (by decide) z0 pureCredit1
  have z2 := pool_join _ _ _ (a := 172) (b := 72) (by decide) z1 pureCredit2
  have z3 := pool_join _ _ _ (a := 244) (b := 80) (by decide) z2 pureCredit3
  have z4 := pool_join _ _ _ (a := 324) (b := 78) (by decide) z3 pureCredit4
  have z5 := pool_join _ _ _ (a := 402) (b := 78) (by decide) z4 pureCredit5
  have z6 := pool_join _ _ _ (a := 480) (b := 60) (by decide) z5 pureCredit6
  have z7 := pool_join _ _ _ (a := 540) (b := 60) (by decide) z6 pureCredit7
  exact z7

theorem pure3577 : Cheap false ⟨3,5,7,7⟩ := by
  apply paidTest_sound (w := ⟨110,110,90,90⟩) (U := [6980, 4840, 3360, 1980, 1320, 660, 440, 330, 220, 110]) (n := 600)
    (C := [(1,660),(2,100),(3,720),(5,440),(6,110),(10,110)])
  rw [paidTest,credit3577]
  decide +kernel

end NDCSGeneral.Q3.Grid
