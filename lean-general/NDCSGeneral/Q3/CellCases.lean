import NDCSGeneral.Q3.CellRow

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

variable {s : Family} {b r z : Int} {p : Nat}

def Short (s : Family) (b r : Int) (k : Nat) :=
  ∃ p L, Leaf p ∧ (∀ q ∈ L, Leaf q) ∧ List.length L < k ∧
    Extra s b r (List.foldl Nat.mul p L)

theorem high_rank (f : Nat → Nat) (S : List Nat) (p k : Nat)
    (cap : ∀ u, f u ≤ 1)
    (low : ∀ L : List Nat, L.Sublist S → L.length < k → f (L.foldl Nat.mul p) = 0) :
    capacity f S p ≤ enough S.length k := by
  induction S generalizing p k with
  | nil =>
    rw [capacity,List.length_nil,enough]
    split
    · exact cap _
    exact Nat.le_of_eq (low [] (.slnil) (by simp; omega))
  | cons q S ih =>
    rw [capacity,List.length_cons,enough]
    apply Nat.add_le_add
    · exact ih _ _ (fun L h e => low L (h.cons q) e)
    apply ih
    intro L h e
    exact low (q::L) (h.cons_cons q) (by simp; omega)

theorem more_bound {k : Nat} (no : ¬Short s b r k) (hp : Leaf p)
    (S : List Nat) (le : ∀ q ∈ S, Leaf q) :
    capacity (more s b r) S p ≤ enough S.length k := by
  apply high_rank _ _ _ _ (fun _ => bit_le _)
  intro L h l
  have n : ¬Extra s b r (L.foldl Nat.mul p) :=
    fun m => no ⟨p,L,hp,(fun q e => le q (h.subset e)),l,m⟩
  simp [bit,n]

theorem short_one : Short s b r 1 ↔ ∃ p, Leaf p ∧ Extra s b r p := by
  constructor
  · rintro ⟨q,L,h,_,l,u⟩
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact ⟨q,h,u⟩
  rintro ⟨q,h,u⟩
  exact ⟨q,[],h,by simp,by decide,u⟩

theorem pool_caps (s : Family) (ne : r%3 ≠ z%3) (p : Nat) (S : List Nat) :
    capacity (pool s r) S p ≤ 4*2^S.length ∧ capacity (pool s z) S p ≤ 4*2^S.length ∧
    capacity (pool s r) S p + capacity (pool s z) S p ≤ 6*2^S.length := by
  refine ⟨capacity_limit (pool_lim s r) _ _,capacity_limit (pool_lim s z) _ _,?_⟩
  rw [←cap_add]
  exact capacity_limit (pool_pair s ne) _ _

theorem omit_pivot {f : Nat → Nat} (cap : ∀ u, f u ≤ 1) (zero : f p = 0)
    (S : List Nat) : capacity f S p + 1 ≤ 2^S.length := by
  induction S with
  | nil => simp [capacity,zero]
  | cons q S ih =>
    have := capacity_limit cap S (p*q)
    rw [capacity,List.length_cons,Nat.pow_succ]; omega

theorem no_extras (cl : Clean s) (h : AtFive s b) (hr : Row s r) (l : width s b r = 2)
    (u : Nat) : more s b r u = 0 := by
  have w := width_eq h hr
  rw [l] at w
  have g : Slot s b r 3 5 ∨ Slot s b r 6 5 := by
    by_cases a : lost15 s b r
    · exact .inl a.1
    by_cases d : lost30 s b r
    · exact .inr d.1
    simp [bit,a,d] at w
  have n : ¬Extra s b r u := fun m =>
    row_meets (v := 1) cl m.2 m.1 g (Nat.gcd_one_right _)
  simp [more,bit,n]

theorem six_hinges {x y u v n : Nat} (e : x+y+1 ≤ n)
    (a : u ≤ 4*n) (b : v ≤ 4*n) (c : u+v ≤ 6*n) (t : Nat) :
    2*(2*(n+x)-t)+(2*(n+x+u)-t)+(2*(2*(n+y)-t)+(2*(n+y+v)-t)) ≤
    2*(2*n-t)+(2*(3*n)-t)+2*(2*(2*n-1)-t)+(2*(6*n-1)-t) := by
  have i : (2*(n+x)-t)+(2*(n+y)-t) ≤ (2*n-t)+(2*(2*n-1)-t) := by omega
  have j : (2*(n+x+u)-t)+(2*(n+y+v)-t) ≤ (2*(3*n)-t)+(2*(6*n-1)-t) := by omega
  omega

theorem five_hinges {y u v n : Nat} (a : u ≤ 4*n) (b : v ≤ 4*n) (c : u+v ≤ 6*n)
    (t : Nat) :
    (2*n-t)+(2*(n+u)-t)+(2*(2*(n+y)-t)+(2*(n+y+v)-t)) ≤
    (2*n-t)+(2*(3*n)-t)+2*(2*(n+y)-t)+(2*(n+y+4*n)-t) := by
  have j : (2*(n+u)-t)+(2*(n+y+v)-t) ≤ (2*(3*n)-t)+(2*(n+y+4*n)-t) := by omega
  omega

theorem six_rows (ne : r%3 ≠ z%3) (nr : ¬Short s b r 1) (nz : ¬Short s b z 1) :
    tab (row s b r 2) + tab (row s b z 2) ≤ tab (byCount sixFee) := by
  rw [←tab_plus]
  apply tab_mono
  intro p hp S _
  obtain ⟨a,d,c⟩ := pool_caps s ne p S
  have no (r : Int) (m : ¬Short s b r 1) : more s b r p = 0 := by
    have n : ¬Extra s b r p := fun e => m (short_one.mpr ⟨p,hp,e⟩)
    simp [more,bit,n]
  have e := omit_pivot (p := p) (fun u => more_pair s b ne u) (by rw [no r nr,no z nz]) S
  rw [cap_add] at e
  exact six_hinges e a d c _

theorem five_rows (cl : Clean s) (h : AtFive s b) (hr : Row s r)
    (l : width s b r = 2) (ne : r%3 ≠ z%3) (nz : ¬Short s b z 4) :
    tab (row s b r 1) + tab (row s b z 2) ≤ tab (byCount fiveFee) := by
  rw [←tab_plus]
  apply tab_mono
  intro p hp S le
  obtain ⟨a,d,c⟩ := pool_caps s ne p S
  have e := more_bound nz hp S le
  have zero : capacity (more s b r) S p = 0 := by
    rw [funext (no_extras cl h hr l),constant_cap,Nat.mul_zero]
  simp only [row,zero,Nat.add_zero,Nat.one_mul,byCount,fiveFee]
  have := five_hinges (y := enough S.length 4) a d c (schedule p)
  omega

end NDCSGeneral.Q3.Cells
