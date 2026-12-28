import NDCSGeneral.Q3.Compose

namespace NDCSGeneral.Q3.DP
open Sieve Tail

variable {X : List Nat} {b m i n z : Nat}

theorem sched_floor (p : Nat) (hp : Leaf p) : floorD p ≤ 2*p-sched p := by
  have := hp.1
  have := hp.ordinary.2.2.1
  have := hp.ordinary.2.2.2
  by_cases s : p < 13
  · rcases (show p=5 ∨ p=7 ∨ p=11 by omega) with rfl|rfl|rfl <;> decide
  rw [show floorD p = 20 by simp [floorD,show p≠5 by omega,show p≠7 by omega,show p≠11 by omega]]
  unfold sched
  by_cases hi : p ≤ 262144
  · rw [if_pos hi, if_neg (by omega : ¬ p < 5), if_neg (by omega : ¬ p < 11)]
    by_cases h23 : p < 23
    · rw [if_pos h23]; omega
    rw [if_neg h23]
    by_cases h53 : p < 53
    · rw [if_pos h53]; omega
    rw [if_neg h53]
    by_cases h97 : p < 97
    · rw [if_pos h97]; omega
    rw [if_neg h97]
    by_cases h191 : p < 191
    · rw [if_pos h191]; omega
    rw [if_neg h191]
    by_cases h367 : p < 367
    · rw [if_pos h367]; omega
    rw [if_neg h367]
    by_cases h691 : p < 691
    · rw [if_pos h691]; omega
    rw [if_neg h691]
    by_cases h1301 : p < 1301
    · rw [if_pos h1301]; omega
    rw [if_neg h1301]
    by_cases h2399 : p < 2399
    · rw [if_pos h2399]; omega
    rw [if_neg h2399]
    by_cases h4253 : p < 4253
    · rw [if_pos h4253]; omega
    rw [if_neg h4253]
    by_cases h7000 : p < 7000
    · rw [if_pos h7000]; omega
    rw [if_neg h7000]
    omega
  rw [if_neg hi]
  split <;> omega

theorem sched_valid (X : List Nat) (pr : ∀ p ∈ X, Leaf p) : valid sched X := by
  intro p hp
  have h := sched_floor p (pr p hp)
  have l : 2 ≤ floorD p := by unfold floorD; split <;> (try split) <;> (try split) <;> decide
  omega

theorem strip_valid (b n : Nat) : valid sched (strip b n) :=
  sched_valid _ fun _ h => ⟨(strip_mem.mp h).2.2.1,(strip_mem.mp h).2.2.2.2⟩

theorem last_growth (hm : 4194304 ≤ m) (lo : ∀ p ∈ X, m < p) (cnt : 11*X.length ≤ m) :
    2*growth sched X ≤ 5*den sched X := by
  have e : growth sched X = growth (fun p => p/2) X ∧ den sched X = den (fun p => p/2) X := by
    clear cnt
    induction X with
    | nil => exact ⟨rfl,rfl⟩
    | cons p X ih =>
      have h := lo p (by simp)
      have hp : sched p = p/2 := by unfold sched; rw [if_neg (by omega),if_neg (by omega)]
      obtain ⟨a,b⟩ := ih (fun q hq => lo q (List.mem_cons_of_mem _ hq))
      simp only [growth,den,a,b,hp,and_self]
  rw [e.1,e.2]
  exact quarter_growth _ _ (by omega) lo cnt

theorem dyadic_step (hm : 4194304 ≤ m) (cnt : 11*(strip m m).length ≤ m)
    (tail : Limit sched X (2673*(m+m)^2) 5120) :
    Limit sched (strip m m ++ X) (2673*m^2) 5120 := by
  have pos : 0 < m := by omega
  have lo : ∀ p ∈ strip m m, m < p := fun _ h => (strip_mem.mp h).1
  apply combine (L := 11*(81*m^3)) (R := 256*m) (strip_valid _ _) tail
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
    (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.pow_pos pos)))
    (by decide : 0 < 2) _ (last_growth hm lo cnt)
  · exact Nat.le_of_eq (by grind)
  intro w c cap S
  have price := block_price (A := 256) (W := 81*m^3) S cap (strip_valid m m)
    (fun p h x => by
      have hp := lo p h
      have e : sched p = p/2 := by unfold sched; rw [if_neg (by omega),if_neg (by omega)]
      rw [e]
      exact (quarter_block x p m hp).1)
  rw [Nat.mul_assoc 11]
  apply Nat.le_trans (Nat.mul_le_mul_left 11 price)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ =
    (256*(11*(strip m m).length))*(c*2^S.length)^3*growth sched (strip m m)))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt))

theorem dyadic_limit (r l : Nat) (hl : 22 ≤ l) :
    Limit sched (strip (2^l) (2^(l+r)-2^l)) (2673*(2^l)^2) 5120 := by
  induction r generalizing l with
  | zero =>
    intro w c cap S
    simp [strip,envelope]
  | succ r ih =>
    have le : 2^(l+1) ≤ 2^(l+1+r) := Nat.pow_le_pow_right (by decide) (by omega)
    have eq : 2^(l+1) = 2^l+2^l := by rw [Nat.pow_succ,Nat.mul_two]
    have h := ih (l+1) (by omega)
    rw [eq] at h
    have sub (a n : Nat) (h : a+a ≤ n) : n-a = a+(n-(a+a)) := by omega
    rw [eq] at le
    rw [show l+(r+1) = l+1+r by omega,sub _ _ le,strip_add]
    exact dyadic_step (Nat.pow_le_pow_right (by decide : 0 < 2) hl) (dyadic_count hl) h

theorem half_growth (hb : 0 < b) (lo : ∀ p ∈ X, b < p ∧ p ≤ 4194304)
    (start : 262144 ≤ b) (cnt : X.length ≤ n) (pos : 14*n < b) :
    (b-14*n)*growth sched X ≤ b*den sched X := by
  have h := growth_ratio (τ := sched) (qs := X) b 14 (fun p e => by
    obtain ⟨h,g⟩ := lo p e
    have eq : sched p = p := by unfold sched; rw [if_neg (by omega),if_pos g]
    rw [eq]
    omega)
  have a := piece b 14 X.length (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := X.length) hb)
  rw [Nat.mul_left_comm _ (b-14*n),Nat.mul_left_comm _ b]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc,← Nat.mul_assoc b]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) a)

theorem band_step (hi : i < 480) (h : ok i = true) (tail : Limit sched X weight (rate (i+1))) :
    Limit sched (strip (endpoint i) 8192 ++ X) weight (rate i) := by
  let b := endpoint i
  let n := num b 8192
  have lo : 262144 ≤ b := by unfold b endpoint; omega
  have ub : b+8192 ≤ 4194304 := by unfold b endpoint; omega
  have pos : 0 < b := by omega
  have cnt : (strip b 8192).length ≤ n := strip_count (by omega) _
  have bounds (p) (e : p ∈ strip b 8192) : b < p ∧ p ≤ 4194304 :=
    ⟨(strip_mem.mp e).1,Nat.le_trans (strip_mem.mp e).2.1 ub⟩
  have test : 14*n < b ∧ b*(weight*32*n+rate (i+1)*(27*b^3)) ≤
      rate i*(b-14*n)*(27*b^3) := of_decide_eq_true h
  apply combine (L := 27*b^3) (R := 32*n) (strip_valid b 8192) tail
    (by decide +kernel) (Nat.mul_pos (by decide) (Nat.pow_pos pos))
    (by omega : 0 < b-14*n) _ (half_growth pos bounds lo cnt test.1)
  · have he := Nat.mul_le_mul_left weight test.2
    apply Nat.le_trans (Nat.le_of_eq _)
    · exact Nat.le_trans he (Nat.le_of_eq (by ac_rfl))
    grind
  intro w c cap S
  have price := block_price (W := 27*b^3) (A := 32) S cap (strip_valid b 8192)
    (fun p e x => by
      obtain ⟨l,g⟩ := bounds _ e
      have eq : sched p = p := by unfold sched; rw [if_neg (by omega),if_pos g]
      rw [eq]
      exact half_block x p b (by omega))
  apply Nat.le_trans price
  rw [Nat.mul_comm (strip b 8192).length, Nat.mul_comm ((c*2^S.length)^3)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cnt))

end NDCSGeneral.Q3.DP
