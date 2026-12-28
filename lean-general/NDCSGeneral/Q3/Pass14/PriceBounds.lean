import NDCSGeneral.Q3.Pass14.SplitBound
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 500000
set_option maxRecDepth 24000

variable {r u v w X : Vec} {B : Choice} {T R : Trials} {i : Share}

theorem fee_mono {g h : ShapeFn} {a b : Nat} (w : Vec) (τ : Schedules)
    (sz : T.length + R.length ≤ 4) (cmp : ∀ x, x ≤ 320 → a*g x ≤ b*h x) :
    ∀ e ∈ coords, ∀ x, x ≤ 20 →
      a*Eleven.fee w τ T R g e x ≤ b*Eleven.fee w τ T R h e x := by
  intro e _ x l
  simp only [Eleven.fee,snap_eq]
  rw [Nat.mul_left_comm a,Nat.mul_left_comm b]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_left_comm a,Nat.mul_left_comm b]
  apply Nat.mul_le_mul_left
  rw [←skip_mul,←skip_mul]
  apply skip_range
  intro k m
  exact cmp _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show T.length+k ≤ 4 by omega)) l)

def lateFee (w : Vec) (B : Choice) (T R : Trials) (i : Share) :=
  Eleven.fee w (schedule B) T R (quoteAt i)

def rowMax (r u v w : Vec) (B : Choice) (T R : Trials) (i : Share) :=
  totalPrice r u v (lateFee w B T R i)

theorem later_single (r u v w : Vec) (B : Choice) (sz : T.length+R.length ≤ 4) (i : Share) :
    3*(Eleven.scale*i.2) * high r u v w B T R (Deep.mixture i.1) ≤
      weight*weight*rowMax r u v w B T R i := by
  let f := Eleven.fee w (schedule B) T R (Deep.mixture i.1)
  have h : LegalFees f := allowed_fees w (schedule B) T R (fun _ => Deep.mixture i.1)
    (fun _ _ => Deep.mixture_convex _) (fun _ _ => mix3 _)
  have cmp := fee_mono w (schedule B) sz (g := Deep.mixture i.1) (h := quoteAt i)
    (a := Eleven.scale*i.2) (b := weight*weight) (fun x _ => quote_bound i x)
  simp only [rowMax,totalPrice,high,←charge_eq]
  rw [←peak_scale,←peak_scale]
  apply peak_order
  intro X x
  rw [Nat.mul_comm 3,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (total_bound h r u v X)) (price_mono14 cmp x r u v)

theorem zero_top (r u v X : Vec) (f : Coord → Nat) :
    priceX r u v X (fun e _ => f e) ≤ priceX r u zeroW zeroW (fun e _ => f e) := by
  unfold priceX
  apply Nat.add_le_add _ (Nat.le_refl _)
  apply vs_mono
  intro e m
  apply Nat.mul_le_mul_right
  apply Nat.sub_le_sub_left
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact Nat.zero_le _

theorem per_x_bound (r u v w : Vec) (B : Choice) (sz : T.length+R.length ≤ 4)
    (x : X ∈ options false) (m : i ∈ basis) :
    priceX r u v X (lateFee w B T R i) ≤ maxCost r u w B T R := by
  have cmp := fee_mono w (schedule B) sz (g := quoteAt i) (h := fun _ => 10^15)
    (a := 1) (b := 1) (fun k l => Nat.mul_le_mul_left _ (quote_small i m k l))
  have z := price_mono14 cmp x r u v
  rw [Nat.one_mul,Nat.one_mul] at z
  refine Nat.le_trans z ?_
  refine Nat.le_trans ?_ (Nat.le_of_eq (priceX_eq r u zeroW zeroW (Eleven.fee w (schedule B) T R (fun _ => 10^15))))
  have eq : Eleven.fee w (schedule B) T R (fun _ => 10^15) =
      fun e _ => e w * (5^T.length * skipLaw (schedule B e) R (fun _ => 10^15)) := by
    funext e y; simp only [Eleven.fee,snap_eq]
  rw [eq]
  exact zero_top r u v X (fun e => e w * (5^T.length * skipLaw (schedule B e) R (fun _ => 10^15)))

theorem row_bound (r u v w : Vec) (B : Choice) (sz : T.length+R.length ≤ 4)
    (m : i ∈ basis) : rowMax r u v w B T R i ≤ maxCost r u w B T R := by
  unfold rowMax totalPrice
  apply peak_upper
  intro X x
  exact per_x_bound r u v w B sz x m

theorem early_single (r u v w : Vec) (B : Choice) (p : Nat) (L T R : Trials) (a : Option Vec) :
    3 * quoteEarly r u v (weightAt w (schedule B) L) (schedule B) p a T R ≤
      earlyPart r u w B p L T R v a := by
  let g := fun e : Coord => Grid.hinge 10 (schedule B e p)
  let f := fun e => Eleven.fee (weightAt w (schedule B) L) (schedule B) T R (g e) e
  have legal : LegalFees f := by
    apply allowed_fees
    · intro e _ x y z l
      exact convex 10 _ _ _ _ l
    intro e _ d x y z t
    simp only [g,Grid.hinge,Nat.mul_add,Nat.mul_left_comm _ 3]
    omega
  have ub (X : Vec) := total_bound legal r u v X
  have mx := peak_order (fun X _ => ub X)
  rw [peak_scale] at mx
  cases a with
  | none => exact mx
  | some x =>
    by_cases e : T = []
    · simp only [quoteEarly,earlyPart,if_pos e]
      exact ub x
    simp only [quoteEarly,earlyPart,if_neg e]
    exact mx

theorem early_total (r u v w : Vec) (B : Choice) (x : Vec) (a b c : Option Vec) :
    3*frontPrice r u v w B x a b c ≤ quick r u w B v x a b c := by
  simp only [quick,frontPrice,stage,Nat.mul_add,←subsets_mul]
  exact Nat.add_le_add (early_single ..) (Nat.add_le_add
    (subsets_mono _ (fun _ _ _ => early_single ..))
    (Nat.add_le_add (subsets_mono _ (fun _ _ _ => early_single ..))
      (subsets_mono _ (fun _ _ _ => early_single ..))))

end NDCSGeneral.Q3.Fourteen
