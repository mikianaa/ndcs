import NDCSGeneral.Q3.NextBase
import NDCSGeneral.Q3.FullBook
import NDCSGeneral.Q3.FurtherBook

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
open Twenty (allocate)
variable {A : LinearBill} {C : Curve} {Q : QuoteFn} {U : List Nat}
  {D : Deep.Book} {t m n : Nat}

theorem stream_discount (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : Stream.validBook D t m (segment 23 n) []) :
    den policy route * Deep.receipts Q C D t (segment 23 n) ≤
      weight * thin policy (slack A C) route 0 1 := by
  obtain ⟨u,v⟩ := credit_same A C Deep.route (fun p h => (strip_mem.mp h).2.1)
  have k := Stream.discount_bound b ub cap le ok
  rw [←u,←v] at k
  rw [split_route,den_append,Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ k)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (thin_keep ..)

theorem stream_normal (b : Positive A 320) (ub : ∀ g, ConvexShape g → ∀ n, A n g ≤ Q g)
    (cap : ∀ k, k < 320 → Q (knot k) ≤ curve C (knot k))
    (le : n ≤ 262121) (ok : Stream.validBook D t m (segment 23 n) [])
    (h : Deep.Shape U) (fit : Fits C U) (M f : Nat)
    (low : den policy (route++strip 1048576 M)*f ≤
      thin policy (fun p j n => A n (scaleAt p j)) (route++strip 1048576 M) 0 1) :
    weight * (weight*f + Deep.receipts Q C D t (segment 23 n)) ≤
      weight * value (scan route Deep.seed).bins U + tailRate * moment3 C * (scan route Deep.seed).st.cube := by
  let F : Score := fun p j n => A n (scaleAt p j)
  have major := Deep.knots b ub cap
  have eq : thin policy (fun p j _ => price C p j) route 0 1 =
      thin policy F route 0 1 + thin policy (slack A C) route 0 1 := by
    rw [←thin_plus]
    congr 1
    funext p j n
    exact (Nat.add_sub_of_le (cap_from_knots b C major p j n)).symm
  obtain ⟨upper,cube⟩ := measured h fit
  rw [eq] at upper
  have vr : valid policy route := legal _ _
  apply Deep.algebra upper (stream_discount b ub cap le ok) cube (den_pos vr)
  apply Nat.le_of_mul_le_mul_right _ (den_pos (legal 1048576 M))
  have z := priced C F (cap_from_knots b C major) M
  rw [den_append] at low
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left weight low) z)

variable {r : Vec} {F G : Choice} {M : Nat}
theorem stream_account (hf : Allowed false F) (hg : Allowed false G)
    (h : Weighted r F G M) {D : Deep.Book} {t m n : Nat}
    (le : n ≤ 262121) (ok : Stream.validBook D t m (segment 23 n) []) :
    Account r (allocate F G) D t n := by
  intro w B v U C sh fit cap
  obtain ⟨cm,leg⟩ := laws v M
  have z := reduced h (by omega) leg _ (front M) cm w
  have law : later r w F G (schedule B) first.reverse =
      fun p j n => chargeAt r w F G (schedule B) first.reverse n (scaleAt p j) :=
    funext fun p => funext fun j => funext fun n => law_eq ..
  rw [law,early_eq] at z
  apply stream_normal (charge_positive hf hg r w (schedule B) first.reverse)
    (fun _ cv => price_max hf hg _ _ _ _ cv) cap le ok sh fit M
  unfold needed
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add'.mpr z



def Paid (r : Vec) (J : Choice) (D : Deep.Book) (t n : Nat) :=
  ∀ w B, good B → ∀ U C, Deep.Shape U → Fits C U →
    (∀ k, k < 320 → invoice r J w B (knot k) ≤ curve C (knot k)) →
    weight * (weight*needed r J w B + Deep.receipts (invoice r J w B) C D t (segment 23 n)) ≤
      weight * value result.bins U + tailRate * moment3 C * result.st.cube

theorem paid {J : Choice} (ok : Account r J D t n) : Paid r J D t n := by
  unfold Account at ok
  rw [scanned] at ok
  exact ok

def Metered (r : Vec) (J : Choice) :=
  Paid r J Stream.chart0 10 4977 ∧ Paid r J Deep.FurtherBookBook 10 228 ∧
  ∀ D : Deep.Book, ∀ t m n, n ≤ 262121 →
    (Deep.validBook D t m (segment 23 n) [] ∨ Stream.validBook D t m (segment 23 n) []) →
    Paid r J D t n

theorem metered (hf : Allowed false F) (hg : Allowed false G) (h : Weighted r F G M) :
    Metered r (allocate F G) := by
  refine ⟨paid (stream_account hf hg h (by decide) Stream.complete),
    paid (account hf hg h (by decide) Deep.FurtherBookCheck),?_⟩
  intro D t m n le ok
  exact ok.elim (fun o => paid (account hf hg h le o))
    (fun o => paid (stream_account hf hg h le o))

end NDCSGeneral.Q3.Next
