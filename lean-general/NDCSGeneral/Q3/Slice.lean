import NDCSGeneral.Q3.Localize

namespace NDCSGeneral.Q3

/-- A literal slot. k = 1,2,3,6 labels the base, A, B, C respectively.
This does not move an unpaired even source to an odd slot. -/
def Slot (s : Family) (b r : Int) (k t : Nat) : Prop :=
  s.mem (k*t) ∧ (2 ∣ k → s.a (k*t) % 2 = b % 2) ∧
    (3 ∣ k → s.a (k*t) % 3 = r % 3)

def Ordinary (t : Nat) : Prop := 1 < t ∧ Sqfree t ∧ ¬2 ∣ t ∧ ¬3 ∣ t

def Good (s : Family) (b r : Int) : Prop :=
  Parity s b ∧ Row s r ∧ ¬Slot s b r 6 1

variable {s : Family} {b r : Int}

theorem good_exists (s : Family) (hb : Parity s b) : ∃ r, Good s b r := by
  obtain ⟨r,hr,hne⟩ := another_row s (s.a 6)
  exact ⟨r,hb,hr,fun h => hne (h.2.2 (by decide))⟩

private theorem coprime6 {t : Nat} (h2 : ¬2 ∣ t) (h3 : ¬3 ∣ t) :
    Nat.gcd 6 t = 1 := by
  have h := Nat.gcd_dvd_right 6 t
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left 6 t
  have le := Nat.gcd_le_left t (by decide : 0 < 6)
  have pos := Nat.gcd_pos_of_pos_left t (by decide : 0 < 6)
  generalize Nat.gcd 6 t = g at *
  have ng2 : ¬2 ∣ g := fun hg => h2 (Nat.dvd_trans hg h)
  have ng3 : ¬3 ∣ g := fun hg => h3 (Nat.dvd_trans hg h)
  have : g ≠ 5 := by intro he; rw [he] at hk; omega
  omega

private theorem common_multiple (n : Nat) :
    ∃ M, Nat.gcd 6 M = 1 ∧ ∀ t, t ≤ n → Nat.gcd 6 t = 1 → t ∣ M := by
  induction n with
  | zero => exact ⟨1,rfl,by intro t ht; have : t = 0 := (by omega); subst t; decide⟩
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih
    by_cases h : Nat.gcd 6 (n+1) = 1
    · refine ⟨(n+1)*M,(Nat.gcd_mul_right_right_of_gcd_eq_one h).trans hM,?_⟩
      intro t ht hc
      by_cases heq : t = n+1
      · exact heq ▸ Nat.dvd_mul_right _ _
      exact Nat.dvd_trans (hm t (by omega) hc) (Nat.dvd_mul_left ..)
    · exact ⟨M,hM,fun t ht hc => hm t (by
        have : t ≠ n+1 := fun e => h (e ▸ hc)
        omega) hc⟩

/-- Simultaneous lift at all residual moduli, with no fixed endpoint. -/
theorem lift_digit (n : Nat) (b r y : Int) :
    ∃ x : Int, x % 2 = b % 2 ∧ x % 3 = r % 3 ∧
      ∀ t, t ≤ n → Ordinary t → InClass y t x := by
  obtain ⟨M,hM,hm⟩ := common_multiple n
  obtain ⟨x,hx,hy⟩ := (classes_meet_iff (3*b+4*r) y 6 M).mpr (by simp [hM])
  change x % 6 = (3*b+4*r) % 6 at hx
  exact ⟨x,by omega,by omega,fun t ht ho =>
    restrict (hm t ht (coprime6 ho.2.2.1 ho.2.2.2)) hy⟩

private theorem factor {d : Nat} (hs : Sqfree d) :
    ∃ k t, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ d = k*t ∧ ¬2 ∣ t ∧ ¬3 ∣ t := by
  have h4 : ¬4 ∣ d := fun h => absurd (hs 2 h) (by decide)
  have h9 : ¬9 ∣ d := fun h => absurd (hs 3 h) (by decide)
  by_cases h : 6 ∣ d
  · obtain ⟨t,he⟩ := h
    exact ⟨6,t,by decide,he,by omega,by omega⟩
  by_cases h2 : 2 ∣ d
  · obtain ⟨t,he⟩ := h2
    exact ⟨2,t,by decide,he,by omega,by omega⟩
  by_cases h3 : 3 ∣ d
  · obtain ⟨t,he⟩ := h3
    exact ⟨3,t,by decide,he,by omega,by omega⟩
  exact ⟨1,d,by decide,(Nat.one_mul d).symm,h2,h3⟩

theorem slice_covers (cov : Covers s) (good : Good s b r) (y : Int) :
    ∃ k t, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6) ∧ Ordinary t ∧ Slot s b r k t ∧
      InClass (s.a (k*t)) t y := by
  obtain ⟨N,hN⟩ := s.finite
  obtain ⟨x,hb,hr,hl⟩ := lift_digit N b r y
  obtain ⟨d,hd,hx⟩ := cov x
  obtain ⟨k,t,hk,rfl,h2,h3⟩ := factor (s.sq d hd)
  have slot : Slot s b r k t := by
    refine ⟨hd,?_,?_⟩
    · intro h
      exact Eq.trans (Eq.symm (restrict (Nat.dvd_trans h (Nat.dvd_mul_right k t)) hx)) hb
    · intro h
      exact Eq.trans (Eq.symm (restrict (Nat.dvd_trans h (Nat.dvd_mul_right k t)) hx)) hr
  have hgt := s.gt _ hd
  have ht : 1 < t := by
    have h0 : t ≠ 0 := by intro h; simp [h] at hgt
    have h1 : t ≠ 1 := by
      rintro rfl
      simp only [Nat.mul_one] at hd hgt
      rcases hk with rfl|rfl|rfl|rfl
      · omega
      · exact good.1 hd (slot.2.1 (by decide))
      · exact good.2.1 hd (slot.2.2 (by decide))
      · exact good.2.2 slot
    omega
  have hdiv := Nat.dvd_mul_left t k
  have ho : Ordinary t := ⟨ht,fun u hu => s.sq _ hd u (Nat.dvd_trans hu hdiv),h2,h3⟩
  have hle := Nat.le_trans (Nat.le_of_dvd (by omega : 0 < k*t) hdiv) (hN _ hd)
  exact ⟨k,t,hk,ho,slot,Eq.trans (Eq.symm (hl t hle ho)) (restrict hdiv hx)⟩

end NDCSGeneral.Q3
