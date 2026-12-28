import NDCSGeneral.Q3.Slice

namespace NDCSGeneral.Q3

variable {s : Family} {b r r' : Int} {t u : Nat}

private theorem odd_gcd {m : Nat} (h : ¬2 ∣ m) : Nat.gcd m 2 = 1 := by
  have le := Nat.gcd_le_right m (by decide : 0 < 2)
  have pos := Nat.gcd_pos_of_pos_right m (by decide : 0 < 2)
  have hne : Nat.gcd m 2 ≠ 2 := fun he => h (Nat.gcd_eq_right_iff_dvd.mp he)
  omega

private theorem nonternary_gcd {m : Nat} (h : ¬3 ∣ m) : Nat.gcd m 3 = 1 := by
  have le := Nat.gcd_le_right m (by decide : 0 < 3)
  have pos := Nat.gcd_pos_of_pos_right m (by decide : 0 < 3)
  have hne : Nat.gcd m 3 ≠ 3 := fun he => h (Nat.gcd_eq_right_iff_dvd.mp he)
  have hne' : Nat.gcd m 3 ≠ 2 := by
    intro he
    have := Nat.gcd_dvd_right m 3
    rw [he] at this
    omega
  omega

private theorem common_factor {g : Nat} (clean : Clean s) (hg : g = 2 ∨ g = 3)
    (ht : 1 < t) (hd : s.mem (g*t)) (he : s.mem (g*u))
    (hdig : s.a (g*t) % g = s.a (g*u) % g) : Nat.gcd t u ≠ 1 := by
  intro h
  have hn : g*t ≠ g*u := by
    intro heq
    have := Nat.mul_left_cancel (by omega : 0 < g) heq
    subst u
    rw [Nat.gcd_self] at h
    omega
  exact clean.separate hd he hn (by rw [Nat.gcd_mul_left,h,Nat.mul_one]) hg hdig

theorem aa (clean : Clean s) (ht : Ordinary t)
    (a : Slot s b r 2 t) (a' : Slot s b r' 2 u) : Nat.gcd t u ≠ 1 :=
  common_factor clean (.inl rfl) ht.1 a.1 a'.1
    ((a.2.1 (by decide)).trans (a'.2.1 (by decide)).symm)

theorem bb (clean : Clean s) (ht : Ordinary t)
    (a : Slot s b r 3 t) (a' : Slot s b r 3 u) : Nat.gcd t u ≠ 1 :=
  common_factor clean (.inr rfl) ht.1 a.1 a'.1
    ((a.2.2 (by decide)).trans (a'.2.2 (by decide)).symm)

/-- The A versus C test works even across rows. -/
theorem ac (clean : Clean s) (ht : Ordinary t)
    (a : Slot s b r 2 t) (c : Slot s b r' 6 u) : Nat.gcd t u ≠ 1 := by
  rw [← Nat.gcd_mul_right_right_of_gcd_eq_one (k := u) (nonternary_gcd ht.2.2.2)]
  have hc := c.1
  have hx := c.2.1 (by decide)
  rw [show 6*u = 2*(3*u) by omega] at hc hx
  exact common_factor clean (.inl rfl) ht.1 a.1 hc ((a.2.1 (by decide)).trans hx.symm)

theorem bc (clean : Clean s) (ht : Ordinary t)
    (a : Slot s b r 3 t) (c : Slot s b r 6 u) : Nat.gcd t u ≠ 1 := by
  rw [← Nat.gcd_mul_right_right_of_gcd_eq_one (k := u) (odd_gcd ht.2.2.1)]
  have hc := c.1
  have hx := c.2.2 (by decide)
  rw [show 6*u = 3*(2*u) by omega] at hc hx
  exact common_factor clean (.inr rfl) ht.1 a.1 hc ((a.2.2 (by decide)).trans hx.symm)

/-- Additional hypothesis for P(6). Q(3) alone does not impose this. -/
theorem cc (no6 : ¬Six s b r) (ht : Ordinary t)
    (c : Slot s b r 6 t) (c' : Slot s b r 6 u) : Nat.gcd t u ≠ 1 := by
  intro h
  have hn : 6*t ≠ 6*u := by
    intro he
    have : t = u := by omega
    subst u
    rw [Nat.gcd_self] at h
    exact Nat.ne_of_gt ht.1 h
  have hg : Nat.gcd (6*t) (6*u) = 6 := by rw [Nat.gcd_mul_left,h,Nat.mul_one]
  have h2 := (c.2.1 (by decide)).trans (c'.2.1 (by decide)).symm
  have h3 := (c.2.2 (by decide)).trans (c'.2.2 (by decide)).symm
  obtain ⟨x,hx,hy⟩ := (classes_meet_iff (s.a (6*t)) (s.a (6*u)) (6*t) (6*u)).mpr
    (by rw [hg]; change _ % 6 = _ % 6; omega)
  have h2x := restrict (show 2 ∣ 6*t by omega) hx
  have h3x := restrict (show 3 ∣ 6*t by omega) hx
  exact no6 ⟨x,⟨_,_,c.1,c'.1,hn,hg,hx,hy⟩,
    Eq.trans h2x (c.2.1 (by decide)),Eq.trans h3x (c.2.2 (by decide))⟩

/-- The only combinatorial input needed here from the three-copy argument.
The labels 1, 3, 6 are three independent possible residues per t. Asking
for occupied slots only weakens the conclusion with distinct tuples. -/
def TripleRepeat : Prop :=
  ∀ (N : Nat) (useSlot : Nat → Nat → Prop) (a : Nat → Nat → Int),
    (∀ y : Int, ∃ k t, (k = 1 ∨ k = 3 ∨ k = 6) ∧ t ≤ N ∧ Ordinary t ∧
      useSlot k t ∧ InClass (a k t) t y) →
    ∃ t u, Ordinary t ∧ Ordinary u ∧ Nat.gcd t u = 1 ∧
      useSlot 1 t ∧ useSlot 3 t ∧ useSlot 6 t ∧
      ((useSlot 1 u ∧ useSlot 3 u) ∨ (useSlot 1 u ∧ useSlot 6 u) ∨
        (useSlot 3 u ∧ useSlot 6 u))

theorem a_exists (T : TripleRepeat) (cov : Covers s) (clean : Clean s) (good : Good s b r) :
    ∃ t, Ordinary t ∧ Slot s b r 2 t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨N,hN⟩ := s.finite
  have h := T N (Slot s b r) (fun k t => s.a (k*t)) (by
    intro y
    obtain ⟨k,t,hk,ht,ha,hx⟩ := slice_covers cov good y
    have hne : k ≠ 2 := by rintro rfl; exact hn ⟨t,ht,ha⟩
    have hle : t ≤ k*t := Nat.le_of_dvd (by have := s.gt _ ha.1; omega) (Nat.dvd_mul_left ..)
    exact ⟨k,t,by omega,Nat.le_trans hle (hN _ ha.1),ht,ha,hx⟩)
  obtain ⟨t,u,ht,_,hg,_,hb,_,hu⟩ := h
  rcases hu with ⟨_,hu⟩ | ⟨_,hu⟩ | ⟨hu,_⟩
  · exact bb clean ht hb hu hg
  · exact bc clean ht hb hu hg
  · exact bb clean ht hb hu hg

theorem no_active_six (T : TripleRepeat) (cov : Covers s) (clean : Clean s)
    (hb : Parity s b) (h6 : s.mem 6) : s.a 6 % 2 ≠ b % 2 := by
  intro he
  obtain ⟨r,hg⟩ := good_exists s hb
  obtain ⟨t,ht,ha⟩ := a_exists T cov clean hg
  have hc : Slot s b (s.a 6) 6 1 := ⟨h6,fun _ => he,fun _ => rfl⟩
  exact ac clean ht ha hc (Nat.gcd_one_right t)

end NDCSGeneral.Q3
