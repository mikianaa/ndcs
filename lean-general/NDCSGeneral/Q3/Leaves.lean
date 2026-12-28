import NDCSGeneral.Q3.Intersection

namespace NDCSGeneral.Q3

/-- Prime of the residual grid. -/
def Leaf (p : Nat) : Prop := 5 ≤ p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

variable {s : Family} {b r : Int} {p q d : Nat}

theorem Leaf.not_small (hp : Leaf p) {k : Nat} (hk : 1 < k) (hl : k < 5) :
    ¬k ∣ p := by
  intro h
  have := hp.1
  have := hp.2 k h
  omega

theorem Leaf.dvd_of_gcd (hp : Leaf p) (h : Nat.gcd p d ≠ 1) : p ∣ d :=
  Nat.gcd_eq_left_iff_dvd.mp ((hp.2 _ (Nat.gcd_dvd_left p d)).resolve_left h)

theorem Leaf.ordinary (hp : Leaf p) : Ordinary p := by
  refine ⟨by have := hp.1; omega,?_,hp.not_small (by decide) (by decide),
    hp.not_small (by decide) (by decide)⟩
  intro k hk
  rcases hp.2 k (Nat.dvd_trans (Nat.dvd_mul_right ..) hk) with h|h
  · exact h
  subst k
  have h5 := hp.1
  have := Nat.le_of_dvd (by omega : 0 < p) hk
  have := Nat.mul_le_mul_left p h5
  omega

/-- A singleton at g*p forces p into every source agreeing at g. -/
theorem force (clean : Clean s) (hp : Leaf p) {g : Nat} (hg : g = 2 ∨ g = 3)
    (hm : s.mem (g*p)) (hd : s.mem d) (hgd : g ∣ d)
    (he : s.a (g*p) % g = s.a d % g) : p ∣ d := by
  obtain ⟨u,rfl⟩ := hgd
  by_cases heq : g*p = g*u
  · rw [← heq]; exact Nat.dvd_mul_left ..
  have h : Nat.gcd p u ≠ 1 := by
    intro h1
    exact clean.separate hm hd heq (by rw [Nat.gcd_mul_left,h1,Nat.mul_one]) hg he
  exact Nat.dvd_trans (hp.dvd_of_gcd h) (Nat.dvd_mul_left ..)

theorem Six.excludes {g : Nat} (h6 : Six s b r) (clean : Clean s) (hp : Leaf p)
    (hg : g = 2 ∨ g = 3) (hm : s.mem (g*p)) :
    s.a (g*p) % g ≠ (if g = 2 then b else r) % g := by
  intro heq
  obtain ⟨x,⟨d,e,hd,he,_,hde,hx,hy⟩,hb,hr⟩ := h6
  have h6g : g ∣ 6 := by rcases hg with rfl|rfl <;> decide
  have hxg : s.a (g*p) % g = x % g := by
    rw [heq]
    rcases hg with rfl|rfl
    · exact hb.symm
    · exact hr.symm
  rw [← hde] at h6g
  have hdg := Nat.dvd_trans h6g (Nat.gcd_dvd_left d e)
  have heg := Nat.dvd_trans h6g (Nat.gcd_dvd_right d e)
  have hpd := force clean hp hg hm hd hdg (hxg.trans (restrict hdg hx))
  have hpe := force clean hp hg hm he heg (hxg.trans (restrict heg hy))
  have h := Nat.dvd_gcd hpd hpe
  rw [hde] at h
  have h5 := hp.1
  have := Nat.le_of_dvd (by decide : 0 < 6) h
  have hn := hp.not_small (k := 2) (by decide) (by decide)
  obtain ⟨k,hk⟩ := h
  have : p ≠ 5 := by intro he'; rw [he'] at hk; omega
  omega

theorem no_active_two_p (H : P6) (cov : Covers s) (clean : Clean s)
    (hb : Parity s b) (hp : Leaf p) (hm : s.mem (2*p)) :
    s.a (2*p) % 2 ≠ b % 2 := by
  obtain ⟨r,_,h6⟩ := some_six H cov clean hb
  exact h6.excludes clean hp (.inl rfl) hm

theorem ternary_row (clean : Clean s) (hd : s.mem d) (hn : d ≠ 3) (h3 : 3 ∣ d) :
    Row s (s.a d) :=
  fun h => clean.separate h hd (Ne.symm hn) (Nat.gcd_eq_left h3) (.inr rfl)

theorem other_rows (H : P6) (cov : Covers s) (clean : Clean s)
    (hb : Parity s b) (hp : Leaf p) (hm : s.mem (3*p))
    (hr : Row s r) (hne : s.a (3*p) % 3 ≠ r % 3) : Six s b r := by
  have h5 := hp.1
  have hl := ternary_row clean hm (by omega) (Nat.dvd_mul_right ..)
  exact (two_rows H cov clean hb hl hr hne).resolve_left
    (fun h => h.excludes clean hp (.inr rfl) hm rfl)

theorem unique_leaf (H : P6) (cov : Covers s) (clean : Clean s)
    (hb : Parity s b) (hp : Leaf p) (hq : Leaf q)
    (hm : s.mem (3*p)) (hn : s.mem (3*q)) : p = q := by
  have h5 := hq.1
  have hl := ternary_row clean hn (by omega) (Nat.dvd_mul_right ..)
  by_cases h : s.a (3*p) % 3 = s.a (3*q) % 3
  · have h1 : Slot s b (s.a (3*q)) 3 p := ⟨hm,by intro h'; omega,fun _ => h⟩
    have h2 : Slot s b (s.a (3*q)) 3 q := ⟨hn,by intro h'; omega,fun _ => rfl⟩
    exact ((hq.2 _ (hp.dvd_of_gcd (bb clean hp.ordinary h1 h2))).resolve_left
      (Nat.ne_of_gt hp.ordinary.1))
  exact False.elim ((other_rows H cov clean hb hp hm hl h).excludes clean hq (.inr rfl) hn rfl)

/-- Literal duplicated pair including the distinct projected residues. -/
def Pair (s : Family) (b : Int) (p : Nat) : Prop :=
  Leaf p ∧ s.mem (3*p) ∧ s.mem (6*p) ∧ s.a (6*p) % 2 = b % 2 ∧
    s.a (3*p) % (3*p : Nat) ≠ s.a (6*p) % (3*p : Nat)

theorem Pair.through (h : Pair s b p) (clean : Clean s) (ht : Ordinary d)
    (ha : Slot s b r 2 d) : p ∣ d := by
  have hc : Slot s b (s.a (6*p)) 6 p :=
    ⟨h.2.2.1,fun _ => h.2.2.2.1,fun _ => rfl⟩
  apply h.1.dvd_of_gcd
  rw [Nat.gcd_comm]
  exact ac clean ht ha hc

theorem c_singleton (clean : Clean s) (hp : Leaf p) (hc : Slot s b r 6 p)
    (ht : Ordinary d) (ha : Slot s b r 2 d ∨ Slot s b r 3 d) : p ∣ d := by
  apply hp.dvd_of_gcd
  rw [Nat.gcd_comm]
  exact ha.elim (fun h => ac clean ht h hc) (fun h => bc clean ht h hc)

end NDCSGeneral.Q3
