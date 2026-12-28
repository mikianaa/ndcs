import NDCSGeneral.Q3.SingleList
import NDCSGeneral.Q3.JoinSeven
import NDCSGeneral.Q3.JoinBoth
import NDCSGeneral.Q3.JoinOther
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
set_option maxRecDepth 45000
variable {U A B C : ListAt} {q : Quote} {j : Bill} {p i : Nat} {S : Trials}
variable {F G : Nat → Test} {x y z : Nat}

def Middle (F : Nat → Test) (x : Nat) :=
  weight*mass schedule head4.reverse (bill schedule F middle) ≤
    den schedule head4 * den schedule middle * x

theorem middle_le (h : ∀ p, Leaf p → 13 < p → ∀ S, (∀ i ∈ S, Leaf i) → F p S ≤ G p S)
    (a : Middle G x) : Middle F x := by
  apply Nat.le_trans _ a
  apply Nat.mul_le_mul_left
  apply mono
  intro S m
  apply bill_mono
  intro p mp R u
  have leaf (i) (mi : i ∈ head4++middle) : Leaf i := start_leaf (middle_eq.symm ▸ mi)
  apply h _ (leaf _ (List.mem_append_right _ mp)) (late_ok p mp).1
  intro i mi
  apply leaf
  exact List.mem_append.mpr ((u i mi).imp (fun v => List.mem_reverse.mp (m.subset v)) id)

theorem middle_fits (fit : Fits U q.k q.ref) (r : Ready q q.ref) (c : Checked q j)
    (x : j.add1 = 0) (y : j.add4 = 0) : Middle (chargeU U) j.base :=
  middle_le (G := price q.k q.ref) (fun _ hp _ _ ps => fits_bound fit hp ps) (fixed_after r c x y)

theorem seven_fit (z : NoOne U) (h : Pinned U 7) : Fits U sevenQ.k sevenQ.ref :=
  one_fit z Cells.leaf_seven h (by decide)

theorem seven_mid (h : Pinned U 7) : Middle (chargeU U) sevenBill.base := by
  have hp := Cells.leaf_seven
  have a : Fits (dropOne U 7) sevenQ.k sevenQ.ref :=
    seven_fit (drop_none hp h) (fun n x => h n x.1)
  apply middle_le _ (middle_fits a (fixed_ready (pattern_color 0 1 0 0 (by decide))
    (pattern_zero 0 1 0 0)) sevenCheck rfl rfl)
  intro p hi l S ps
  have u := drop_cap (U := U) hp hi ps
  rw [if_neg (by omega : p ≠ 7),Nat.add_zero] at u
  unfold chargeU; omega

theorem middle_sum (a : Middle (chargeU A) x) (b : Middle (chargeU B) y)
    (c : Middle (chargeU C) z) : Middle (thrice (rowFee (lists A B C))) (x+y+z) := by
  apply middle_le (G := fun p S => chargeU A p S + chargeU B p S + chargeU C p S)
  · intro p _ _ S _
    simp only [thrice,rowFee,lists_cap,chargeU]; omega
  have e (V W : Nat → Test) : bill schedule (fun p S => V p S + W p S) middle =
      fun S => bill schedule V middle S + bill schedule W middle S := by
    funext S; exact bill_add .. 
  rw [Middle,e,e,plus,plus,Nat.mul_add,Nat.mul_add,
    Nat.mul_add (den schedule head4 * _),Nat.mul_add (den schedule head4 * _)]
  exact Nat.add_le_add (Nat.add_le_add a b) c

theorem fuse (a : Middle F x)
    (h : weight*bill schedule F head4 [] + den schedule head4*x ≤ den schedule head4*y) :
    Priced F y := by
  have j := bill_join F head4 middle []
  rw [mass,mass,List.append_nil] at j
  rw [Priced,middle_eq,j,den_append]
  exact rank_join (Nat.le_refl _) a h

def wide7 (n : Nat) := if 7 ∣ n then 1 else 0

def thin7 (L : Trials) (n : Nat) := if 7 ∣ n ∧ n ≠ 7 ∧ n ∉ L then 1 else 0

def early7 (L : Trials) (p : Nat) (S : Trials) :=
  2*(2^S.length+3*capacity (thin7 L) S p)-schedule p

theorem thin_le (z : NoOne U) (h : Pinned U 7) (m : ∀ i ∈ S, ¬U i) (n : Nat) :
    indicator U n ≤ thin7 S n := by
  by_cases a : U n
  · have ne : n ≠ 7 := by rintro rfl; exact z 7 Cells.leaf_seven a
    have no : n ∉ S := fun v => m _ v a
    simp [thin7,h n a,ne,no,indicator,bit,a]
  simp [indicator,bit,a]

def sevenLimit := 762444*10^30
def sparseLimit := 676507*10^30

theorem thin_price (z : NoOne U) (h : Pinned U 7) (m : ∀ i ∈ S, ¬U i)
    (test : weight*bill schedule (early7 S) head4 [] + den schedule head4*sevenBill.base ≤
      den schedule head4*x) : Priced (chargeU U) x := by
  apply fuse (seven_mid h)
  apply Nat.le_trans _ test
  apply Nat.add_le_add (Nat.mul_le_mul_left _ _) (Nat.le_refl _)
  apply bill_mono
  intro p _ R _
  have := capacity_order (thin_le z h m) R p
  unfold chargeU early7; omega

theorem through7 (h : Pinned U 7) : Priced (chargeU U) (sevenLimit+500*10^33) := by
  apply add_single Cells.leaf_seven
  · exact thin_price (S := []) (drop_none Cells.leaf_seven h) (fun n m => h n m.1)
      (by simp) (by decide +kernel)
  have x := single_price (by decide : 0 < 1) (Nat.mul_one 7) (strip_nd 4 16380)
    (valid_schedule 4 16380)
  rw [show 2*7-schedule 7 = 12 by decide] at x
  unfold Priced lineFine thrice beginList weight
  rw [bill_add,bill_add]; omega

theorem sparse7 (z : NoOne U) (h : Pinned U 7) (miss : ¬U 35 ∨ (¬U 77 ∧ ¬U 91)) :
    Priced (chargeU U) sparseLimit := by
  rcases miss with m|m
  · exact thin_price (S := [35]) z h (by simp [m]) (by decide +kernel)
  exact thin_price (S := [77,91]) z h (by simp [m]) (by decide +kernel)

end NDCSGeneral.Q3.Thirteen
