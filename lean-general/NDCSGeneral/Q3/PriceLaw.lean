import NDCSGeneral.Q3.VectorTest

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {r u v w X Y Z S : Vec} {B : Choice} {T R : Trials}

theorem linear_price (r u v w : Vec) (τ : Schedules) (T R : Trials) (X Y Z S : Vec)
    (a : Nat) (f g : ShapeFn) :
    contribution r u v w τ T R (fun i => f i + a*g i) X Y Z S =
    contribution r u v w τ T R f X Y Z S + a*contribution r u v w τ T R g X Y Z S := by
  have plus (b c d x y z t : Nat) (f g : ShapeFn) :
      Pure.bill b c d (fun i => f i + a*g i) x y z t =
        Pure.bill b c d f x y z t + a*Pure.bill b c d g x y z t := by
    simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.mul_left_comm _ a]; omega
  simp only [contribution,plus,skip_add,skip_mul,Nat.mul_add,Nat.mul_left_comm (5^_) a,
    vs_add,vs_mul]

theorem scale_price (r u v w : Vec) (τ : Schedules) (T R : Trials) (X Y Z S : Vec)
    (a : Nat) (g : ShapeFn) :
    contribution r u v w τ T R (fun i => a*g i) X Y Z S =
      a*contribution r u v w τ T R g X Y Z S := by
  have m (b c d x y z t : Nat) (f : ShapeFn) :
      Pure.bill b c d (fun i => a*f i) x y z t =
        a*Pure.bill b c d f x y z t := by
    simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.mul_left_comm a]
  simp only [contribution,m,skip_mul,Nat.mul_left_comm (5^_) a,vs_mul]

theorem pack_price (r u v w : Vec) (τ : Schedules) (T R : Trials) (X Y Z S : Vec) (L : Deep.Shares) :
    contribution r u v w τ T R (fun k => pack L (fun i => quoteAt i k)) X Y Z S =
      pack L (fun i => contribution r u v w τ T R (quoteAt i) X Y Z S) := by
  induction L with
  | nil =>
    simpa only [pack,Nat.zero_mul] using scale_price r u v w τ T R X Y Z S 0 id
  | cons i L ih =>
    simp only [pack]
    rw [linear_price,ih]

theorem coord_ok {e : Coord} (he : e ∈ coords) (x : Vec) (m : x ∈ options false) : e x ≤ 5 := by
  obtain ⟨a,b,c,d⟩ := option_bound m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl <;> assumption

theorem price_mono (r u v w : Vec) (τ : Schedules)
    (sz : T.length + R.length ≤ 4)
    (x : X ∈ options false) (y : Y ∈ options false) (z : Z ∈ options false) (s : S ∈ options false)
    {f g : ShapeFn} (h : ∀ k, k ≤ 320 → f k ≤ g k) :
    contribution r u v w τ T R f X Y Z S ≤ contribution r u v w τ T R g X Y Z S := by
  apply vs_mono
  intro e m
  apply Nat.mul_le_mul_left
  apply skip_range
  intro i l
  have bound (j : Nat) (hj : j ≤ 20) := h (2^(T.length+i)*j)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : T.length+i ≤ 4)) hj)
  have := coord_ok m X x; have := coord_ok m Y y; have := coord_ok m Z z; have := coord_ok m S s
  exact pool_mono _ _ _ (bound _ (by omega)) (bound _ (by omega)) (bound _ (by omega)) (bound _ (by omega))

theorem quote_small (i : Share) (m : i ∈ basis) (k : Nat) (l : k ≤ 320) :
    quoteAt i k ≤ 10^15 := by
  apply Nat.le_trans _ (last_column i m)
  have t : Deep.mixture i.1 k ≤ Deep.mixture i.1 320 :=
    (linear_curve i.1).2 _ _ (fun j => Nat.sub_le_sub_right l j)
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ t) _) _)

def high (r u v w : Vec) (B : Choice) (T R : Trials) (g : ShapeFn) :=
  peak fun X => peak fun Y => peak fun Z => peak fun S =>
    contribution r u v w (schedule B) T R g X Y Z S

def due (r u v w : Vec) (B : Choice) (T R : Trials) :=
  tally basis fun i => high r u v w B T R (quoteAt i)

theorem four_bound {L : Deep.Shares} {U : Nat} (f : Vec → Vec → Vec → Vec → Rates)
    (h : ∀ X ∈ options false, ∀ Y ∈ options false, ∀ Z ∈ options false, ∀ S ∈ options false,
      withinBox L U (f X Y Z S)) :
    tally L (fun i => peak fun X => peak fun Y => peak fun Z => peak fun S =>
      f X Y Z S i) ≤ cost L.length U := by
  apply box_sum
  refine box_peak (F := fun X i => peak fun Y => peak fun Z => peak fun S => f X Y Z S i) ?_
  intro X x
  refine box_peak (F := fun Y i => peak fun Z => peak fun S => f X Y Z S i) ?_
  intro Y y
  refine box_peak (F := fun Z i => peak fun S => f X Y Z S i) ?_
  intro Z z
  exact box_peak (F := f X Y Z) (h X x Y y Z z)

theorem ticket_bound {U c : Nat} (sz : T.length + R.length ≤ 4)
    (h : ticket r u v w B T R U c) : due r u v w B T R ≤ c := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,test,List.all_eq_true,
    charge_eq,table_eq,←basis_size] at h
  obtain ⟨⟨⟨q,p⟩,b⟩,rfl⟩ := h
  have qq := fun X x Y y Z z S s => q X x Y y Z z S s
  refine four_bound (L := basis) (U := U) (fun X Y Z S i =>
    contribution r u v w (schedule B) T R (quoteAt i) X Y Z S) ?_
  intro X x Y y Z z S s
  refine within_pack (f := fun i => contribution r u v w (schedule B) T R (quoteAt i) X Y Z S)
    p ?_ ?_
  · have a := qq X x Y y Z z S s
    rw [←pack_price]; exact a
  intro i m
  exact Nat.le_trans (price_mono r u v w (schedule B) sz x y z s (g := fun _ => 10^15)
    (quote_small i m)) b

end NDCSGeneral.Q3.Eleven
