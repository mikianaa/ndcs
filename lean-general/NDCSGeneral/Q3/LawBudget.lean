import NDCSGeneral.Q3.PriceLaw

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {r u v w : Vec} {J B : Choice}

theorem peak_order {f g : Vec → Nat} (h : ∀ i ∈ options false, f i ≤ g i) :
    peak f ≤ peak g := peak_upper (fun i m => Nat.le_trans (h i m) (peak_le g m))

theorem round_high (r u v w : Vec) (B : Choice) (T R : Trials)
    (sz : T.length + R.length ≤ 4) (i : Share) :
    scale*i.2 * high r u v w B T R (Deep.mixture i.1) ≤
      weight*weight * high r u v w B T R (quoteAt i) := by
  unfold high
  rw [←peak_scale,←peak_scale]
  apply peak_order; intro X x
  rw [←peak_scale,←peak_scale]
  apply peak_order; intro Y y
  rw [←peak_scale,←peak_scale]
  apply peak_order; intro Z z
  rw [←peak_scale,←peak_scale]
  apply peak_order; intro S s
  rw [←scale_price,←scale_price]
  exact price_mono _ _ _ _ _ sz x y z s (fun k _ => quote_bound i k)

theorem sum_subsets (L : Deep.Shares) (H : Trials) (F : Share → PairTest) :
    tally L (fun i => subsets H (F i)) = subsets H (fun T R => tally L (fun i => F i T R)) := by
  induction H generalizing F with
  | nil => rfl
  | cons p H ih =>
    simp only [subsets,tally_add]
    rw [ih (fun i T R => F i (p::T) R),ih (fun i T R => F i T (p::R))]

def sumPrice (r u v w : Vec) (B : Choice) :=
  subsets first.reverse (due r u v w B)

theorem later_price (r w : Vec) (J B : Choice) :
    scale * chargeSum basis (invoice r J w B) ≤ weight*weight * sumPrice r (J 11) (J 77) w B := by
  let f := fun (i : Share) T R =>
    scale*i.2 * high r (J 11) (J 77) w B T R (Deep.mixture i.1)
  have eq : scale * chargeSum basis (invoice r J w B) =
      tally basis (fun i => subsets first.reverse (f i)) := by
    simp only [chargeSum,invoice,groupPrice,f,high,subsets_mul,tally_mul,Nat.mul_assoc]
  rw [eq,sum_subsets,sumPrice,←subsets_mul]
  apply subsets_mono
  intro T R e
  have sz : T.length + R.length ≤ 4 := by
    rw [←List.length_append,←e.length_eq]; exact Nat.le_refl _
  unfold due
  rw [←tally_mul]
  exact tally_le (fun i _ => round_high _ _ _ _ _ T R sz i)

def targetAt (r u v w : Vec) (B : Choice) :=
  target r u v (weightAt w (schedule B) first)

theorem budget (h : inequality r J w B Stream.chart0 10 4977) :
    scale * targetAt r (J 11) (J 77) w B ≤
    sumPrice r (J 11) (J 77) w B + scale * earlyCost r w J B := by
  have t := Nat.le_trans (Nat.mul_le_mul_left scale (required h)) (later_price r w J B)
  rw [Nat.mul_left_comm] at t
  have z := Nat.le_of_mul_le_mul_left t (by decide : 0 < weight*weight)
  rw [needed,Nat.mul_sub] at z
  exact Nat.sub_le_iff_le_add.mp z

theorem reject {a c : Nat} (g : good B) (early : earlyCost r w J B ≤ a)
    (late : sumPrice r (J 11) (J 77) w B ≤ c)
    (strict : c + scale*a < scale*targetAt r (J 11) (J 77) w B)
    (all : ∀ w B, good B → inequality r J w B Stream.chart0 10 4977) : False :=
  Nat.not_le_of_gt strict (Nat.le_trans (budget (all w B g))
    (Nat.add_le_add late (Nat.mul_le_mul_left _ early)))

end NDCSGeneral.Q3.Eleven
