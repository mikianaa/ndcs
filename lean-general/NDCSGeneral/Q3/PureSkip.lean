import NDCSGeneral.Q3.PureBoard

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail

def skip11 (f : Score) : Score := fun p j d => if p = 11 then 0 else f p j d
def rebate (r w : Vec) (U : List Nat) (F : Choice) : Score :=
  fun p j d => tariff U p j - skip11 (offer r w F) p j d

theorem skip11_peak {r w : Vec} {U : List Nat} {F : Choice}
    (h : Peaks false r w U) (hf : Allowed false F) (X : Trials) :
    thin plan (skip11 (offer r w F)) X 0 1 + thin plan (rebate r w U F) X 0 1 =
      thin plan (fun p j _ => tariff U p j) X 0 1 := by
  have e := thin_linear (τ := plan) (skip11 (offer r w F)) (rebate r w U F) 1 1 X 0 1
  simp only [Nat.one_mul] at e
  rw [←e]
  congr 1
  funext p j n
  apply Nat.add_sub_of_le
  unfold skip11; split
  · exact Nat.zero_le _
  exact joint_bound h (hf n) (hf (n*7)) p j

theorem past_eleven (n : Nat) : strip 7 (4+n) = 11::strip 11 n := by
  rw [strip_add,show strip 7 4 = [11] from (strip_segment (by decide)).trans (by decide)]
  rfl

def savings (r w : Vec) (U : List Nat) (n : Nat) :=
  weight * tariff U 11 0 / 16 + gather false r w U (segment 11 n) [11]

theorem rebate_price {F : Choice} {r w : Vec} {U : List Nat}
    (cap : Allowed false F) (n : Nat) (le : n ≤ 262133) :
    den plan route * savings r w U n ≤ weight*thin plan (rebate r w U F) route 0 1 := by
  have h := gather_bound (r := r) (w := w) (U := U) cap (strip 11 n) (strip (11+n) (262133-n)) [11]
  rw [←strip_add,Nat.add_sub_of_le le,strip_segment (b := 11) (n := n) (by omega)] at h
  let X := strip 11 262133
  have eq : route = 11::X := past_eleven 262133
  have cmp (j d) : thin plan (gap r w U F) X j d ≤ thin plan (rebate r w U F) X j d := by
    apply thin_mono
    intro p k i
    unfold rebate gap skip11; split <;> omega
  have a : history [11] (thin plan (gap r w U F) X) ≤
      history [11] (thin plan (rebate r w U F) X) := by
    rw [history_cons,history_cons]
    exact Nat.add_le_add (Nat.add_le_add (cmp _ _) (cmp _ _)) (Nat.mul_le_mul_left _ (cmp _ _))
  have l := Nat.le_trans h (Nat.mul_le_mul_left weight a)
  rw [eq,savings,Nat.mul_add]
  change _ ≤ weight*history [] (thin plan (rebate r w U F) (11::X))
  rw [thin_step,Nat.mul_add]
  apply Nat.add_le_add
  · change (16 * den plan X) * (weight * tariff U 11 0 / 16) ≤ weight*(den plan X*tariff U 11 0)
    rw [Nat.mul_comm 16,Nat.mul_assoc,Nat.mul_left_comm weight]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  rw [den] at l
  rw [den]
  simpa only [den,Nat.mul_one] using l

def LateCheap (r : Vec) :=
  ∃ w, ∀ F, Allowed false F → ∀ m,
    thin plan (skip11 (offer r w F)) (strip 7 (262137+m)) 0 1 <
      total r w * den plan (strip 7 (262137+m))

def lateTest (r w : Vec) (U : List Nat) (C : Curve) (n : Nat) :=
  testKnots false r w U C && decide (n ≤ 262133) &&
  decide (weight * value meter128.bins U + rate 0 * moment3 C * meter128.st.cube <
    weight * (weight * total r w + savings r w U n))
theorem lateTest_sound {r w : Vec} {U : List Nat} {C : Curve} {n : Nat}
    (h : lateTest r w U C n) : LateCheap r := by
  simp only [lateTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ok,le⟩,margin⟩ := h
  obtain ⟨shape,fits,peak⟩ := knots_sound ok
  refine ⟨w,?_⟩
  intro F hf m
  let Y := strip 262144 m
  have a := rebate_price (r := r) (w := w) (U := U) hf n le
  obtain ⟨b,c⟩ := grid_total shape
  have eq : scan route seed = meter128 := grid_scan
  rw [eq] at b c
  rw [←thin_bill _ _ _ 1,show ([] : Trials).length = 0 from rfl,←skip11_peak peak hf] at b
  have v : valid plan route := valid_plan _ _
  have lt := gap_algebra b a c (den_pos v) margin
  have z := continuation_price C route Y v (limit_plan m)
  rw [correct_price fits,←skip11_peak peak hf,←skip11_peak peak hf] at z
  have pos : 0 < den plan Y := den_pos (valid_plan _ _)
  have ex : strip 7 (262137+m) = route++Y := strip_add 7 262137 m
  rw [ex,den_append]
  have nonneg : thin plan (rebate r w U F) route 0 1 * den plan Y ≤
      thin plan (rebate r w U F) (route++Y) 0 1 := by
    suffices ∀ X j d, thin plan (rebate r w U F) X j d * den plan Y ≤
        thin plan (rebate r w U F) (X++Y) j d from this route 0 1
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
    (thin plan (rebate r w U F) route 0 1)] at z
  have d := Nat.mul_le_mul_left weight nonneg
  rw [Nat.add_mul,Nat.mul_assoc weight (total r w * den plan route),
    Nat.mul_assoc (total r w)] at k
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  omega
end NDCSGeneral.Q3.Grid
