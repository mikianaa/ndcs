import NDCSGeneral.Q3.GridSaving
import NDCSGeneral.Q3.GridJoin

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail

def test (mixed : Bool) (r w : Vec) (U : List Nat) (C : Curve) (n : Nat) :=
  testKnots mixed r w U C && decide (n ≤ 262137) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube <
    weight * (weight * total r w + collect mixed r w U (segment 7 n) []))

def Cheap (mixed : Bool) (r : Vec) :=
  ∃ w, ∀ F, Allowed mixed F → ∀ m,
    thin plan (offer r w F) (strip 7 (262137+m)) 0 1 <
      total r w * den plan (strip 7 (262137+m))

theorem test_sound {mixed : Bool} {r w : Vec} {U : List Nat} {C : Curve} {n : Nat}
    (h : test mixed r w U C n) : Cheap mixed r := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ok,le⟩,margin⟩ := h
  obtain ⟨shape,fits,peak⟩ := knots_sound ok
  refine ⟨w,?_⟩
  intro F hf m
  let Y := strip 262144 m
  have a := collect_price (r := r) (w := w) (U := U) hf n le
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

end NDCSGeneral.Q3.Grid
