import NDCSGeneral.Q3.Pass14.PriceBounds
namespace NDCSGeneral.Q3.Fourteen
open DP Sieve Three Grid Twenty Pure Tail After Next Eleven
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {r u v w X : Vec} {B : Choice} {T R : Trials} {i : Share}

theorem pack_skip (t : Nat → Nat) (R : Trials) (F : Nat → Rates) :
    skipLaw t R (fun j => pack basis (F j)) =
    pack basis (fun i => skipLaw t R (fun j => F j i)) := by
  induction R generalizing F with
  | nil => rfl
  | cons p R ih =>
    rw [skipLaw,ih (fun j => F (j+1)),ih,mul_pack,mul_pack,←Factor.pack_sum]
    rfl

theorem pack_fee (w : Vec) (B : Choice) (T R : Trials) (e : Coord) (x : Nat) :
    Eleven.fee w (schedule B) T R table e x =
      pack basis (fun i => lateFee w B T R i e x) := by
  simp only [lateFee,Eleven.fee,snap_eq,table_eq,packed,pack_skip,mul_pack]

theorem solo_pack (r u v w : Vec) (B : Choice) (T R : Trials) (X : Vec) :
    solo r u v (Eleven.fee w (schedule B) T R table) X =
      pack basis (fun i => solo r u v (lateFee w B T R i) X) := by
  simp only [solo,vs,pack_fee,mul_pack,←Factor.pack_sum]

theorem pair_pack (d : Coord → Nat) (w : Vec) (B : Choice) (T R : Trials) (X Y : Vec) :
    pairPart d (Eleven.fee w (schedule B) T R table) X Y =
      pack basis (fun i => pairPart d (lateFee w B T R i) X Y) := by
  simp only [pairPart,triplePart,vs,pack_fee,mul_pack,←Factor.pack_sum]

theorem triple_pack (w : Vec) (B : Choice) (T R : Trials) (X Y : Vec) :
    triplePart (Eleven.fee w (schedule B) T R table) X Y =
      pack basis (fun i => triplePart (lateFee w B T R i) X Y) := by
  simp only [triplePart,vs,pack_fee,mul_pack,←Factor.pack_sum]

theorem parts_le (r u v X : Vec) (f : Fees) {Y : Vec} (m : Y ∈ options false) :
    pairPart (fun e => 10-e u) f X Y ≤ priceX r u v X f ∧
    pairPart (fun e => e r-1) f X Y ≤ priceX r u v X f ∧
    triplePart f X Y ≤ priceX r u v X f := by
  have z : priceX r u v X f = solo r u v f X +
      (peak (pairPart (fun e => 10-e u) f X) +
      peak (pairPart (fun e => e r-1) f X) + peak (triplePart f X)) := rfl
  rw [z]
  have := peak_le (pairPart (fun e => 10-e u) f X) m
  have := peak_le (pairPart (fun e => e r-1) f X) m
  have := peak_le (triplePart f X) m
  omega

theorem inside_pack (r u v w : Vec) (B : Choice) (T R : Trials) (X : Vec)
    (h : ∀ i ∈ basis, priceX r u v X (lateFee w B T R i) < flag) :
    solo r u v (Eleven.fee w (schedule B) T R table) X +
      block packedPeak r u (Eleven.fee w (schedule B) T R table) X =
    pack basis (fun i => priceX r u v X (lateFee w B T R i)) := by
  let f := Eleven.fee w (schedule B) T R table
  let H := lateFee w B T R
  let a := fun e : Coord => 10-e u
  let b := fun e : Coord => e r-1
  change solo r u v f X + (packedPeak (pairPart a f X) + packedPeak (pairPart b f X) +
    packedPeak (triplePart f X)) = _
  have l (Y : Vec) (m : Y ∈ options false) (i : Share) (_s : i ∈ basis) :=
    parts_le r u v X (H i) m
  have pair (d : Coord → Nat) (ok : ∀ Y ∈ options false, ∀ i ∈ basis,
      pairPart d (H i) X Y < flag) :
      packedPeak (pairPart d f X) = pack basis (fun i => peak (pairPart d (H i) X)) := by
    have eq : pairPart d f X = fun Y => pack basis (fun i => pairPart d (H i) X Y) :=
      funext fun Y => pair_pack .. 
    rw [eq]
    exact peak_pack (fun Y i => pairPart d (H i) X Y) ok
  have triple : packedPeak (triplePart f X) = pack basis (fun i => peak (triplePart (H i) X)) := by
    have eq : triplePart f X = fun Y => pack basis (fun i => triplePart (H i) X Y) :=
      funext fun Y => triple_pack ..
    rw [eq]
    exact peak_pack (fun Y i => triplePart (H i) X Y)
      (fun Y m i s => Nat.lt_of_le_of_lt (l Y m i s).2.2 (h i s))
  rw [pair a (fun Y m i s => Nat.lt_of_le_of_lt (l Y m i s).1 (h i s)),
      pair b (fun Y m i s => Nat.lt_of_le_of_lt (l Y m i s).2.1 (h i s)),triple]
  unfold f
  rw [solo_pack,←Factor.pack_sum,←Factor.pack_sum,←Factor.pack_sum]
  rfl

theorem fast_pack (r u v w : Vec) (B : Choice) (sz : T.length+R.length ≤ 4)
    (lt : maxCost r u w B T R < flag) :
    fastMax r u w B T R v = pack basis (rowMax r u v w B T R) := by
  let F := fun X i => priceX r u v X (lateFee w B T R i)
  have small : ∀ X ∈ options false, ∀ i ∈ basis, F X i < flag :=
    fun _ x _ m => Nat.lt_of_le_of_lt (per_x_bound r u v w B sz x m) lt
  refine Eq.trans ?_ (peak_pack F small)
  unfold fastMax packedPeak
  dsimp only
  apply congrArg (List.foldl pick 0)
  apply List.map_congr_left
  intro X x
  exact inside_pack r u v w B T R X (small X x)

end NDCSGeneral.Q3.Fourteen
