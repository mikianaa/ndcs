import NDCSGeneral.Q3.Basic

namespace NDCSGeneral.Q3

variable {s : Family} {p : Nat} {c : Int}

def CutCompatible (s : Family) (p : Nat) (c : Int) : Prop :=
  s.mem p → s.a p % p = c % p

/-- Replace everything prescribing the removed digit by the single class at p.
Availability means that the old class of modulus p, if present, was on that digit. -/
def cut (s : Family) (p : Nat) (c : Int) (hp : 1 < p) (hs : Sqfree p) : Family where
  mem d := d = p ∨ (s.mem d ∧ d ≠ p ∧ (p ∣ d → s.a d % p ≠ c % p))
  a d := if d = p then c else s.a d
  finite := by
    obtain ⟨N,hN⟩ := s.finite
    refine ⟨N+p, ?_⟩
    rintro d (rfl | ⟨hd,_⟩)
    · omega
    · have := hN d hd
      omega
  gt := by
    rintro d (rfl | ⟨hd,_⟩)
    · exact hp
    · exact s.gt _ hd
  sq := by
    rintro d (rfl | ⟨hd,_⟩)
    · exact hs
    · exact s.sq _ hd

variable {hp : 1 < p} {hs : Sqfree p}

theorem cut_covers (h : Covers s) (hc : CutCompatible s p c) :
    Covers (cut s p c hp hs) := by
  intro x
  by_cases hx : x % p = c % p
  · exact ⟨p,.inl rfl,by simpa [cut, InClass] using hx⟩
  obtain ⟨d,hd,hdx⟩ := h x
  have hn : d ≠ p := by
    rintro rfl
    exact hx (Eq.trans hdx (hc hd))
  refine ⟨d,.inr ⟨hd,hn,fun hpd he => hx (Eq.trans (restrict hpd hdx) he)⟩,?_⟩
  simpa [cut,hn] using hdx

theorem cut_hit {g : Nat} {x : Int}
    (h : Hit (cut s p c hp hs) g x) (hpc : p ∣ g ∨ ¬g ∣ p) :
    Hit s g x ∧ (p ∣ g → x % p ≠ c % p) := by
  obtain ⟨d,e,hd,he,hn,hg,hx,hy⟩ := h
  have hgd : g ∣ d := hg ▸ Nat.gcd_dvd_left d e
  have hge : g ∣ e := hg ▸ Nat.gcd_dvd_right d e
  have active (m : Nat) (hm : (cut s p c hp hs).mem m)
      (hmx : InClass ((cut s p c hp hs).a m) m x) (hgm : g ∣ m) :
      (m = p ∧ x % p = c % p) ∨
      (s.mem m ∧ InClass (s.a m) m x ∧ (p ∣ g → x % p ≠ c % p)) := by
    rcases hm with rfl | ⟨hm,hmn,ha⟩
    · exact .inl ⟨rfl,by simpa [cut,InClass] using hmx⟩
    have hmx' : InClass (s.a m) m x := by simpa [cut,hmn] using hmx
    refine .inr ⟨hm,hmx',?_⟩
    intro hpg
    have hpm := Nat.dvd_trans hpg hgm
    exact fun heq => ha hpm (Eq.trans (Eq.symm (restrict hpm hmx')) heq)
  rcases active d hd hx hgd with ⟨rfl,h1⟩ | ⟨hd',hx',h1⟩ <;>
    rcases active e he hy hge with ⟨rfl,h2⟩ | ⟨he',hy',h2⟩
  · exact False.elim (hn rfl)
  · exact False.elim (h2 (hpc.resolve_right (fun hn' => hn' hgd)) h1)
  · exact False.elim (h1 (hpc.resolve_right (fun hn' => hn' hge)) h2)
  · exact ⟨⟨d,e,hd',he',hn,hg,hx',hy'⟩,h1⟩

private theorem small_sq (p : Nat) (hp : p = 2 ∨ p = 3) : Sqfree p := by
  intro k hk
  have h := Nat.le_of_dvd (by omega : 0 < p) hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  by_cases h' : 2 ≤ k
  · have := Nat.mul_le_mul h' h'
    omega
  omega

def Parity (s : Family) (b : Int) : Prop := s.mem 2 → s.a 2 % 2 ≠ b % 2
def Row (s : Family) (r : Int) : Prop := s.mem 3 → s.a 3 % 3 ≠ r % 3

def Six (s : Family) (b r : Int) : Prop :=
  ∃ x, Hit s 6 x ∧ x % 2 = b % 2 ∧ x % 3 = r % 3

/-- Two available rows cannot both be free of meetings at six, conditional on P(6). -/
theorem two_rows (H : P6) (cov : Covers s) (clean : Clean s) {b r t : Int}
    (hb : Parity s b) (hr : Row s r) (ht : Row s t) (hne : r % 3 ≠ t % 3) :
    Six s b r ∨ Six s b t := by
  let z := 3 - r % 3 - t % 3
  let u := cut s 2 (b+1) (by decide) (small_sq 2 (.inl rfl))
  let v := cut u 3 z (by decide) (small_sq 3 (.inr rfl))
  have hu : Covers u := cut_covers cov (by
    intro h
    have := hb h
    change s.a 2 % 2 = (b+1) % 2
    omega)
  have hv : Covers v := cut_covers hu (by
    intro h
    have h3 : s.mem 3 := (Or.resolve_left h (by decide : (3:Nat) ≠ 2)).1
    have := hr h3
    have := ht h3
    change u.a 3 % 3 = z % 3
    simp [u,cut,z]
    omega)
  obtain ⟨x,hx|hx|hx⟩ := H v hv
  · have a : Hit u 2 x := (cut_hit hx (by decide)).1
    exact False.elim (clean x (.inl (cut_hit a (by decide)).1))
  · have a : Hit u 3 x := (cut_hit hx (by decide)).1
    exact False.elim (clean x (.inr (cut_hit a (by decide)).1))
  · obtain ⟨a,ha⟩ := cut_hit hx (by decide)
    obtain ⟨h6,hb'⟩ := cut_hit a (by decide)
    have h2 : x % 2 ≠ (b+1) % 2 := hb' (by decide)
    have h3 : x % 3 ≠ z % 3 := ha (by decide)
    have hrt : x % 3 = r % 3 ∨ x % 3 = t % 3 := by unfold z at h3; omega
    exact hrt.imp (fun h => ⟨x,h6,by omega,h⟩) (fun h => ⟨x,h6,by omega,h⟩)

theorem another_row (s : Family) (r : Int) : ∃ t, Row s t ∧ r % 3 ≠ t % 3 := by
  by_cases h : r % 3 = (s.a 3 + 1) % 3
  · exact ⟨s.a 3 + 2,fun _ => by omega,by omega⟩
  · exact ⟨s.a 3 + 1,fun _ => by omega,h⟩

theorem some_six (H : P6) (cov : Covers s) (clean : Clean s) {b : Int}
    (hb : Parity s b) : ∃ r, Row s r ∧ Six s b r := by
  obtain ⟨r,hr,_⟩ := another_row s 0
  obtain ⟨t,ht,hne⟩ := another_row s r
  exact (two_rows H cov clean hb hr ht hne).elim
    (fun h => ⟨r,hr,h⟩) (fun h => ⟨t,ht,h⟩)

end NDCSGeneral.Q3
