import NDCSGeneral.Q3.ExtraGate

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells
variable {a b c p : Nat} {D P : Trials}

theorem digits_prime (hp : Prime p) : p=11 ∨ p=13 ∨ p=17 ∨ 19 ≤ p := by
  have := hp.2
  have h := hp.1.ordinary
  have t := h.2.2.1
  have z := h.2.2.2
  have m : p ≠ 15 := by intro e; apply z; rw [e]; decide
  omega

theorem den_floor (hp : Prime p) :
    16 ≤ 2*p-plan p ∧ (p ≠ 11 → 20 ≤ 2*p-plan p) ∧ (p ≠ 11 → p ≠ 13 → 24 ≤ 2*p-plan p) := by
  by_cases h : p < 3000
  · have e : (segment 7 2993).all (fun q => decide
        (16 ≤ 2*q-plan q ∧ (q ≠ 11 → 20 ≤ 2*q-plan q) ∧ (q ≠ 11 → q ≠ 13 → 24 ≤ 2*q-plan q))) = true :=
      by decide +kernel
    rw [←strip_segment (by decide : 7+2993 ≤ 262144),List.all_eq_true] at e
    exact of_decide_eq_true (e p (strip_mem.mpr ⟨hp.2,by omega,hp.1.1,hp.1.ordinary.1,hp.1.2⟩))
  have z : 24 ≤ 2*p-plan p := by
    rw [plan]
    by_cases b : p>262144
    · rw [if_pos b,sched,if_neg (by omega : ¬p≤262144)]; split <;> omega
    rw [if_neg b]
    simp only [if_neg (show ¬p<17 by omega),if_neg (show ¬p<19 by omega),if_neg (show ¬p<29 by omega),
      if_neg (show ¬p<41 by omega),if_neg (show ¬p<47 by omega),if_neg (show ¬p<53 by omega),
      if_neg (show ¬p<73 by omega),if_neg (show ¬p<97 by omega),if_neg (show ¬p<139 by omega),
      if_neg (show ¬p<173 by omega),if_neg (show ¬p<179 by omega),if_neg (show ¬p<263 by omega),
      if_neg (show ¬p<331 by omega),if_neg (show ¬p<499 by omega),if_neg (show ¬p<613 by omega),
      if_neg (show ¬p<619 by omega),if_neg (show ¬p<929 by omega),if_neg (show ¬p<1151 by omega),
      if_neg (show ¬p<1153 by omega),if_neg (show ¬p<1709 by omega),if_neg (show ¬p<2083 by omega),
      if_neg (show ¬p<2111 by omega),if_neg h]
    omega
  omega

theorem floor_pair (ha : Prime a) (hb : Prime b) (ne : a ≠ b) :
    320 ≤ (2*a-plan a)*(2*b-plan b) := by
  by_cases e : a=11
  · exact Nat.mul_le_mul (den_floor ha).1 ((den_floor hb).2.1 (by omega))
  exact Nat.mul_le_mul ((den_floor ha).2.1 e) (den_floor hb).1

theorem floor_triple (ha : Prime a) (hb : Prime b) (hc : Prime c) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : 7680 ≤ (2*a-plan a)*((2*b-plan b)*(2*c-plan c)) := by
  rcases (show (a≠11 ∧ a≠13) ∨ (b≠11 ∧ b≠13) ∨ (c≠11 ∧ c≠13) by omega) with h|h|h
  · exact Nat.mul_le_mul ((den_floor ha).2.2 h.1 h.2) (floor_pair hb hc bc)
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul ((den_floor hb).2.2 h.1 h.2) (floor_pair ha hc ac)
  rw [Nat.mul_comm (2*b-plan b),Nat.mul_left_comm]
  exact Nat.mul_le_mul ((den_floor hc).2.2 h.1 h.2) (floor_pair ha hb ab)

theorem floor_bound (nd : D.Nodup) (pr : ∀ q ∈ D, Prime q)
    (l : 1 ≤ D.length) (k : D.length ≤ 3) :
    floorD D.length * 2^D.length ≤ den plan D := by
  match D with
  | [] => simp at l
  | [a] => simpa [floorD,den] using (den_floor (pr a (by simp))).1
  | [a,b] =>
    simp at nd
    simpa [floorD,den] using floor_pair (pr a (by simp)) (pr b (by simp)) nd
  | [a,b,c] =>
    simp at nd
    simpa [floorD,den] using floor_triple (pr a (by simp)) (pr b (by simp))
      (pr c (by simp)) nd.1.1 nd.1.2 nd.2
  | _::_::_::_::_ => simp at k

theorem earliest (nd : D.Nodup) (pr : ∀ q ∈ D, Prime q) (hp : Prime p)
    (lt : ∀ q ∈ D, q < p) (l : 1 ≤ D.length) : least D.length ≤ p := by
  rcases digits_prime hp with rfl|rfl|rfl|u
  · have h : D ⊆ [] := by
      intro q m; have := digits_prime (pr q m); have := lt q m; omega
    have z : D.length ≤ 0 := slot_length nd h; omega
  · have h : D ⊆ [11] := by
      intro q m; have := digits_prime (pr q m); have := lt q m; simp; omega
    have := slot_length nd h; simp at this
    rw [least,if_pos (by omega)]; exact Nat.le_refl _
  · have h : D ⊆ [11,13] := by
      intro q m; have := digits_prime (pr q m); have := lt q m; simp; omega
    have := slot_length nd h; simp at this
    unfold least; split <;> first | omega | split <;> omega
  unfold least; split <;> first | omega | split <;> omega

end NDCSGeneral.Q3.Grid
