import NDCSGeneral.Q3.SevenRate

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {A B C U : ListAt} {q : Quote} {j : Bill} {p : Nat} {s : Family} {b r : Int}

def Linked (U V : ListAt) := ∀ n m, U n → V m → Nat.gcd n m ≠ 1

theorem head_leaf (h : p ∈ head4) : Leaf p :=
  start_leaf (middle_eq.symm ▸ List.mem_append_left middle h)

def Across (U : ListAt) (p : Nat) := ∀ n, U n → 7 ∣ n ∨ (5 ∣ n ∧ p ∣ n)

theorem linked_across (hp : Leaf p) (h : Linked B C) (a : C 35) (c : C (7*p)) : Across B p := by
  intro n m
  by_cases e : 7 ∣ n
  · exact .inl e
  have t (q : Nat) (hq : Leaf q) (z : C (7*q)) : q ∣ n := by
    have x := h _ _ m z
    rw [Nat.gcd_comm,Nat.gcd_mul_right_left_of_gcd_eq_one
      (Atom.coprime ⟨Cells.leaf_seven.ordinary.1,Cells.leaf_seven.2⟩ e)] at x
    exact hq.dvd_of_gcd x
  exact .inr ⟨t 5 leaf5 a,t p hp c⟩

theorem across_fit (z : NoOne U) (hp : Leaf p) (ne : 5 ≠ p) (h : Across U p)
    {f : Nat → Nat} (i : 2 ≤ f 7) (l : 1 ≤ f 5) (v : 1 ≤ f p) :
    Fits U ⟨2,2,2⟩ f := by
  intro a L ha ps m
  have t : For a L := ⟨ha,ps⟩
  refine .inl ⟨positive z ha m,?_⟩
  rcases h _ m with u|⟨x,y⟩
  · exact Nat.le_trans i (one (occurs t Cells.leaf_seven u) f)
  exact Nat.le_trans (Nat.add_le_add l v) (two (occurs t leaf5 x) (occurs t hp y) ne f)

def cross7 (p n : Nat) :=
  if n ≠ 7 ∧ (7 ∣ n ∨ (5 ∣ n ∧ p ∣ n)) then 1 else 0

def fixed7 (p n : Nat) := 1+wide7 n+cross7 p n+thin7 [] n

theorem first_cap (u : Pinned A 7) (z : NoOne B) (x : Across B p)
    (y : NoOne C) (v : Pinned C 7) (n : Nat) : lists A B C n ≤ fixed7 p n := by
  have a : indicator A n ≤ wide7 n := by
    by_cases m : A n
    · simp [indicator,bit,wide7,m,u n m]
    simp [indicator,bit,m]
  have d : indicator B n ≤ cross7 p n := by
    by_cases m : B n
    · have l : n ≠ 7 := by rintro rfl; exact z 7 Cells.leaf_seven m
      rw [cross7,if_pos ⟨l,x n m⟩]; exact bit_le _
    simp [indicator,bit,m]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left a 1) d) (thin_le y v (by simp) n)

theorem fixed_contra (cov : Covers s) (g : Good s b r)
    (dom : ∀ n, mass4 s b r n ≤ lists A B C n)
    (u : Pinned A 7) (z : NoOne B) (x : Across B p) (y : NoOne C) (v : Pinned C 7)
    {a lim : Nat} (m : Middle (chargeU B) a)
    (test : weight*bill schedule (thrice (rowFee (fixed7 p))) head4 [] +
      den schedule head4*(sevenBill.base + a + sevenBill.base) ≤ den schedule head4*lim)
    (lt : lim < 3*(weight-beyond-endTotal)) : False := by
  apply contradiction3 cov g (lists_max A B C) dom _ lt
  apply fuse (middle_sum (seven_mid u) m (seven_mid v))
  apply Nat.le_trans _ test
  apply Nat.add_le_add (Nat.mul_le_mul_left _ _) (Nat.le_refl _)
  apply bill_mono
  intro i _ S _
  have := capacity_order (first_cap u z x y v) S i
  unfold thrice rowFee; omega

theorem seven_row (cov : Covers s) (g : Good s b r)
    (dom : ∀ n, mass4 s b r n ≤ lists A B C n)
    (u : Pinned A 7) (z : NoOne B) (m : Cheap B) (y : NoOne C) (v : Pinned C 7)
    (h : Linked B C) : False := by
  by_cases miss : ¬C 35 ∨ (¬C 77 ∧ ¬C 91)
  · exact contradiction3 cov g (lists_max A B C) dom
      (price_three (through7 u) m (sparse7 y v miss)) (by decide +kernel)
  have a : C 35 := Classical.byContradiction (fun n => miss (.inl n))
  by_cases e : C 77
  · have hp : Leaf 11 := head_leaf (by decide)
    have x := linked_across hp h a e
    have f : Fits B bothQ.k bothQ.ref := across_fit z hp (by decide) x (by decide) (by decide) (by decide)
    exact fixed_contra (lim := 28828*10^32) cov g dom u z x y v
      (middle_fits f (fixed_ready (pattern_color 1 4 1 0 (by decide)) (pattern_zero 1 4 1 0))
        bothCheck rfl rfl) (by decide +kernel) (by decide +kernel)
  have d : C 91 := Classical.byContradiction (fun n => miss (.inr ⟨e,n⟩))
  have hp : Leaf 13 := head_leaf (by decide)
  have x := linked_across hp h a d
  have f : Fits B otherQ.k otherQ.ref := across_fit z hp (by decide) x (by decide) (by decide) (by decide)
  exact fixed_contra (lim := 28828*10^32) cov g dom u z x y v
    (middle_fits f (fixed_ready (pattern_color 1 4 0 1 (by decide)) (pattern_zero 1 4 0 1))
        otherCheck rfl rfl) (by decide +kernel) (by decide +kernel)

theorem single_row (cov : Covers s) (g : Good s b r)
    (dom : ∀ n, mass4 s b r n ≤ lists A B C n) (hp : Leaf p) (l : 7 ≤ p)
    (u : Pinned A p) (z : NoOne B) (m : Cheap B) (y : NoOne C) (v : Pinned C p)
    (h : Linked B C) : False := by
  by_cases e : p = 7
  · subst p; exact seven_row cov g dom u z m y v h
  exact large_row cov g dom hp (by have := Nine.tiers hp; omega) u m y v

end NDCSGeneral.Q3.Thirteen
