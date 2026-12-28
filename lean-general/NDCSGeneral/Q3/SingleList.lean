import NDCSGeneral.Q3.RowLower
import NDCSGeneral.Q3.RoleTable

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {U A B C : ListAt} {p a b c n i : Nat} {S : Trials}

def Cheap (U : ListAt) := Priced (chargeU U) singleLimit

theorem fan_price (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (hc : Leaf c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : Fan U p a b c) : Cheap U :=
  fits_price (star_fit z hp ha hb hc ab ac bc all) (star_price rfl rfl)

theorem classified_price (o : Solid U) (z : NoOne U) (r : Rule U) : Cheap U := by
  cases r with
  | rank4 np nt => exact fits_price (high_fit o z np nt) (high_price rfl rfl)
  | triple _ _ _ hp ha hb _ _ _ np _ all =>
    exact fits_price (triple_fit o z hp ha hb np all) (triple_price rfl rfl)
  | pair _ _ hp ha pa _ only all =>
    exact fits_price (pair_fit o z hp ha pa only all) (pair_price rfl rfl)
  | fork _ _ _ hp ha hb pa pb ab _ _ only all =>
    exact fits_price (fork_fit o z hp ha hb pa pb ab only all) (fork_price rfl rfl)
  | triangle _ _ _ hp ha hb pa pb ab _ _ _ all =>
    exact fits_price (double_fit z hp ha hb pa pb ab all) (triangle_price rfl rfl)
  | star arms =>
    obtain ⟨p,a,b,c,hp,ha,hb,hc,_,_,_,ab,ac,bc,_,_,_,all⟩ := arms
    exact fan_price z hp ha hb hc ab ac bc (fun n m => all n (.inl ⟨m,m⟩))

theorem intersecting (o : Solid U) (z : NoOne U) (h : Meet U) : Cheap U :=
  classified_price o z (classify h)

def dropOne (U : ListAt) (q : Nat) (n : Nat) := U n ∧ n ≠ q

def Pinned (U : ListAt) (p : Nat) := ∀ n, U n → p ∣ n

theorem drop_none (hp : Leaf p) (m : Pinned U p) : NoOne (dropOne U p) :=
  fun _ hi x => x.2 (leaf_eq hp hi (m _ x.1)).symm

theorem cap_same (d : ¬n ∣ p) (S : Trials) :
    capacity (indicator U) S n ≤ capacity (indicator (dropOne U p)) S n := by
  induction S generalizing n with
  | nil =>
    have ne : n ≠ p := by rintro rfl; exact d (Nat.dvd_refl _)
    simp [capacity,indicator,dropOne,ne]
  | cons q S ih =>
    rw [capacity,capacity]
    apply Nat.add_le_add (ih d)
    exact ih (fun x => d (Nat.dvd_trans (Nat.dvd_mul_right ..) x))

theorem drop_cap (hp : Leaf p) (hi : Leaf i) (ps : ∀ a ∈ S, Leaf a) :
    capacity (indicator U) S i ≤ capacity (indicator (dropOne U p)) S i + if i=p then 1 else 0 := by
  by_cases e : i=p
  · subst i
    rw [if_pos rfl]
    induction S with
    | nil =>
      simp only [capacity]
      exact Nat.le_trans (bit_le _) (Nat.le_add_left ..)
    | cons q S ih =>
      have v := (ps q (by simp)).ordinary.1
      have l : p < p*q := by have := Nat.mul_lt_mul_of_pos_left v (by have := hp.1; omega : 0 < p); simpa using this
      have g := cap_same (U := U) (p := p) (n := p*q)
        (fun dv => Nat.not_le_of_gt l (Nat.le_of_dvd (by have := hp.1; omega) dv)) S
      specialize ih (fun a m => ps a (List.mem_cons_of_mem _ m))
      rw [capacity,capacity]; omega
  rw [if_neg e,Nat.add_zero]
  exact cap_same (fun d => e (leaf_eq hi hp d)) S

def lineFine (p : Nat) := thrice (single p 1)

theorem fine_paid (hp : 16 ≤ 2*p-schedule p) : Priced (lineFine p) (375*10^33) := by
  have x := single_price (by decide : 0 < 1) (Nat.mul_one p) (strip_nd 4 16380)
    (valid_schedule 4 16380)
  have y := Nat.le_trans (Nat.mul_le_mul_right _ hp) x
  unfold Priced lineFine thrice beginList weight
  rw [bill_add,bill_add]; omega

theorem add_single (hp : Leaf p) {z r : Nat} (m : Priced (chargeU (dropOne U p)) z)
    (t : Priced (lineFine p) r) : Priced (chargeU U) (z+r) := by
  have le := pr_le (F := chargeU U) (G := fun i S => chargeU (dropOne U p) i S + lineFine p i S)
    (by
      intro i hi S ps
      have := drop_cap (U := U) hp hi ps
      simp only [lineFine,thrice,single,Nat.mul_one,chargeU]
      by_cases e : i=p <;> simp only [e,↓reduceIte] at this ⊢ <;> omega)
  rw [bill_add] at le
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_add,Nat.mul_add (den schedule beginList)]
  exact Nat.add_le_add m t

theorem away (hp : Leaf p) (l : 11 ≤ p) (z : NoOne U) (pin : Pinned U p) :
    Priced (chargeU U) largeLimit :=
  fits_price (one_fit (f := paint [p] []) z hp pin (paint_lo (by simp) _)) (large_price l)

theorem large_single (hp : Leaf p) (l : 11 ≤ p) (pin : Pinned U p) :
    Priced (chargeU U) (largeLimit+375*10^33) :=
  add_single hp (away hp l (drop_none hp pin) (fun n m => pin n m.1))
    (fine_paid (second_floor hp (by omega)))

theorem cheap_row {s : Family} {b r : Int} (cov : Covers s) (good : Good s b r)
    (dom : ∀ n, mass4 s b r n ≤ lists A B C n) (x : Cheap A) (y : Cheap B) (z : Cheap C) : False :=
  contradiction3 cov good (lists_max A B C) dom (price_three x y z) (by decide +kernel)

theorem large_row {s : Family} {b r : Int} (cov : Covers s) (good : Good s b r)
    (dom : ∀ n, mass4 s b r n ≤ lists A B C n) (hp : Leaf p) (l : 11 ≤ p)
    (pin : Pinned A p) (y : Cheap B) (z : NoOne C) (pinC : Pinned C p) : False :=
  contradiction3 cov good (lists_max A B C) dom
    (price_three (large_single hp l pin) y (away hp l z pinC)) (by decide +kernel)

end NDCSGeneral.Q3.Thirteen
