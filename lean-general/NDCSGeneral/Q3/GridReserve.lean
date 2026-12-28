import NDCSGeneral.Q3.GridTest

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail
variable {mixed : Bool} {F : Choice} {r w : Vec} {U : List Nat}

def fourRefunds (mixed : Bool) (r w : Vec) (U : List Nat) (p : Nat) (H : Trials) :=
  refund mixed r w U p H 0 + refund mixed r w U p H 1 + refund mixed r w U p H 2 + refund mixed r w U p H 3

theorem fourRefunds_le (cap : Allowed mixed F) (H : Trials) (p : Nat) :
    den plan (p::H) * fourRefunds mixed r w U p H ≤ weight * pivot (gap r w U F) p H := by
  apply Nat.le_of_mul_le_mul_left _ (miss_pos H)
  rw [←Nat.mul_assoc,Nat.mul_comm (factors missWt H),Nat.mul_left_comm (factors missWt H)]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pivot_lower (r := r) (w := w) (U := U) cap H p))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (poly_trunc H _ 4))
  unfold fourRefunds
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (refund_le mixed r w U p H 0)
    (refund_le mixed r w U p H 1)) (refund_le mixed r w U p H 2)) (refund_le mixed r w U p H 3))
  rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
  simp [dot,DP.read]

def gather (mixed : Bool) (r w : Vec) (U : List Nat) : Trials → Trials → Nat
  | [], _ => 0
  | p::X, H => fourRefunds mixed r w U p H + gather mixed r w U X (p::H)


theorem gather_bound (cap : Allowed mixed F) (X Y H : Trials) :
    den plan H * den plan (X++Y) * gather mixed r w U X H ≤
      weight * history H (thin plan (gap r w U F) (X++Y)) := by
  induction X generalizing H with
  | nil => simp [gather]
  | cons p X ih =>
    rw [List.cons_append,thin_step,gather,Nat.mul_add,Nat.mul_add weight]
    apply Nat.add_le_add
    · have e := Nat.mul_le_mul_left (den plan (X++Y)) (fourRefunds_le (r := r) (w := w) (U := U) cap H p)
      rw [den] at e
      rw [den]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans e (Nat.le_of_eq (by ac_rfl)))
    specialize ih (p::H)
    rw [den] at ih
    rw [den]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ih


theorem gather_price (cap : Allowed mixed F) (n : Nat) (le : n ≤ 262137) :
    den plan route * gather mixed r w U (segment 7 n) [] ≤
    weight*thin plan (gap r w U F) route 0 1 := by
  have h := gather_bound (r := r) (w := w) (U := U) cap (strip 7 n) (strip (7+n) (262137-n)) []
  rw [←strip_add,Nat.add_sub_of_le le,strip_segment (b := 7) (n := n) (by omega),den,Nat.one_mul] at h
  exact h


def rent := 73*10^33
def reserve (w : Vec) := (w.b+w.c+w.d)*rent

theorem gap_algebra_extra {D W A B F G C R Z L H : Nat}
    (base : W*(A+B) ≤ D*Z) (discount : D*L ≤ W*B)
    (cube : W*G ≤ D*C) (pos : 0 < D) (margin : W*Z+R*C+W*H < W*(W*F+L)) :
    W*A+R*G+D*H < W*(F*D) := by
  apply Nat.lt_of_mul_lt_mul_left (a := W)
  have g := Nat.mul_lt_mul_of_pos_left margin pos
  have j := Nat.mul_le_mul_left W base
  have d := Nat.mul_le_mul_left W discount
  have k := Nat.mul_le_mul_left R cube
  grind

def trial (mixed : Bool) (r w : Vec) (U : List Nat) (C : Curve) (n : Nat) :=
  testKnots mixed r w U C && decide (n ≤ 262137) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube + weight * reserve w <
    weight * (weight * total r w + gather mixed r w U (segment 7 n) []))

def Room (mixed : Bool) (r : Vec) :=
  ∃ w, ∀ F, Allowed mixed F → ∀ m,
    weight*thin plan (offer r w F) (strip 7 (262137+m)) 0 1 +
      den plan (strip 7 (262137+m))*reserve w < weight*(total r w * den plan (strip 7 (262137+m)))

theorem trial_sound {mixed : Bool} {r w : Vec} {U : List Nat} {C : Curve} {n : Nat}
    (h : trial mixed r w U C n) : Room mixed r := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at h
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
  have lt := gap_algebra_extra b a c (den_pos v) margin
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
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc weight (total r w * den plan route),
    Nat.mul_assoc (total r w)] at k
  rw [Nat.mul_right_comm (den plan route) (reserve w)] at k
  omega

end NDCSGeneral.Q3.Grid
