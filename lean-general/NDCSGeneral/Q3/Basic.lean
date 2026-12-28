import Std

/-! Standalone version of the integer semantics in NDCS.Basic.
The support is a bounded predicate on naturals. One residue function ensures
distinct moduli. No external packages are needed for these modules. -/
namespace NDCSGeneral.Q3

def InClass (a : Int) (d : Nat) (x : Int) : Prop := x % d = a % d

theorem restrict {d m : Nat} {a x : Int} (hd : m ∣ d) (h : InClass a d x) :
    InClass a m x := by
  have hd' := Int.ofNat_dvd.mpr hd
  unfold InClass at *
  rw [← Int.emod_emod_of_dvd x hd', ← Int.emod_emod_of_dvd a hd', h]

private theorem bezout (d e : Nat) :
    ∃ u v : Int, (Nat.gcd d e : Int) = d * u + e * v := by
  by_cases h : d = 0
  · exact ⟨0, 1, by simp [h]⟩
  obtain ⟨u,v,hu⟩ := bezout (e % d) d
  have hdiv := congrArg Int.ofNat (Nat.mod_add_div e d)
  change ((e % d + d * (e / d) : Nat) : Int) = e at hdiv
  rw [Int.natCast_add, Int.natCast_mul] at hdiv
  refine ⟨v - (e / d : Nat) * u, u, ?_⟩
  rw [Nat.gcd_rec, hu, show ((e % d : Nat) : Int) = e - (d : Int) * (e / d : Nat) by omega]
  grind
termination_by d
decreasing_by exact Nat.mod_lt _ (by omega)

theorem classes_meet_iff (a b : Int) (d e : Nat) :
    (∃ x, InClass a d x ∧ InClass b e x) ↔
    a % (Nat.gcd d e : Int) = b % (Nat.gcd d e : Int) := by
  constructor
  · rintro ⟨x,hx,hy⟩
    exact Eq.trans (Eq.symm (restrict (Nat.gcd_dvd_left d e) hx))
      (restrict (Nat.gcd_dvd_right d e) hy)
  intro h
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm)
  obtain ⟨u,v,hu⟩ := bezout d e
  rw [hu] at hk
  refine ⟨a + d * (u * k), Int.add_mul_emod_self_left .., ?_⟩
  unfold InClass
  rw [show a + d * (u * k) = b + e * (-(v * k)) by grind]
  exact Int.add_mul_emod_self_left ..

def Sqfree (d : Nat) : Prop := ∀ k : Nat, k*k ∣ d → k = 1

structure Family where
  mem : Nat → Prop
  a : Nat → Int
  finite : ∃ N, ∀ d, mem d → d ≤ N
  gt : ∀ d, mem d → 1 < d
  sq : ∀ d, mem d → Sqfree d

def Covers (s : Family) : Prop := ∀ x : Int, ∃ d, s.mem d ∧ InClass (s.a d) d x

def Hit (s : Family) (g : Nat) (x : Int) : Prop :=
  ∃ d e, s.mem d ∧ s.mem e ∧ d ≠ e ∧ Nat.gcd d e = g ∧
    InClass (s.a d) d x ∧ InClass (s.a e) e x

def Target : Prop := ∀ s, Covers s → ∃ x, Hit s 2 x ∨ Hit s 3 x
def P6 : Prop := ∀ s, Covers s → ∃ x, Hit s 2 x ∨ Hit s 3 x ∨ Hit s 6 x
def Clean (s : Family) : Prop := ∀ x, ¬ (Hit s 2 x ∨ Hit s 3 x)

theorem hit_iff (s : Family) (g : Nat) :
    (∃ x, Hit s g x) ↔ ∃ d e, s.mem d ∧ s.mem e ∧ d ≠ e ∧ Nat.gcd d e = g ∧
    s.a d % g = s.a e % g := by
  constructor
  · rintro ⟨x,d,e,hd,he,hn,rfl,hx,hy⟩
    exact ⟨d,e,hd,he,hn,rfl,(classes_meet_iff ..).mp ⟨x,hx,hy⟩⟩
  rintro ⟨d,e,hd,he,hn,rfl,h⟩
  obtain ⟨x,hx,hy⟩ := (classes_meet_iff ..).mpr h
  exact ⟨x,d,e,hd,he,hn,rfl,hx,hy⟩

theorem Clean.separate {s : Family} (h : Clean s) {d e g : Nat}
    (hd : s.mem d) (he : s.mem e) (hne : d ≠ e)
    (hg : Nat.gcd d e = g) (hg' : g = 2 ∨ g = 3) : s.a d % g ≠ s.a e % g := by
  intro heq
  obtain ⟨x,hx⟩ := (hit_iff s g).mpr ⟨d,e,hd,he,hne,hg,heq⟩
  apply h x
  rcases hg' with rfl | rfl
  · exact .inl hx
  · exact .inr hx

end NDCSGeneral.Q3
