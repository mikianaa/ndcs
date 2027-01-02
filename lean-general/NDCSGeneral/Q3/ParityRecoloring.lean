import NDCSGeneral.Q3.Basic

/-!
# Parity recoloring

On an admissible parity, project each modulus to its odd core. The graph
connects active occurrences whose core gcd is 3 and whose residues agree
modulo 3. Condition H is NoTwo together with R1/R2 on at least one admissible
parity. Recolor all incident occurrences as even moduli, and assign exactly
one even lift for every duplicated core. A modulus 2 covers the other parity.

This module proves the reduction from the Q(3) target, both strict inclusions
on finite families, the all-odd consequence, and logical equivalence of the
universal target. The unconditional integration is in ParityRecoloringFinal.
-/
namespace NDCSGeneral.Q3.Parity
open NDCSGeneral.Q3

set_option autoImplicit false
set_option maxHeartbeats 0

def core (d : Nat) : Nat := if d % 2 = 0 then d / 2 else d

theorem core_odd_eq {d : Nat} (h : d % 2 = 1) : core d = d := by
  simp [core, h]
theorem core_even_eq {d : Nat} (h : d % 2 = 0) : d = 2 * core d := by
  simp [core, h]
  omega
theorem core_twice (d : Nat) : core (2*d) = d := by
  have h : (2*d)%2 = 0 := by omega
  simp [core, h]
theorem core_dvd (d : Nat) : core d ∣ d := by
  by_cases h : d%2=0
  · exact ⟨2, by have e := core_even_eq h; omega⟩
  · have ho : d%2=1 := by omega
    rw [core_odd_eq ho]
    exact Nat.dvd_refl d
theorem d_dvd_twice_core (d : Nat) : d ∣ 2*core d := by
  by_cases h : d%2=0
  · rw [← core_even_eq h]
    exact Nat.dvd_refl d
  · have ho : d%2=1 := by omega
    rw [core_odd_eq ho]
    exact Nat.dvd_mul_left d 2
theorem sq_of_dvd {a b : Nat} (h : a ∣ b) (hs : Sqfree b) : Sqfree a :=
  fun k hk => hs k (Nat.dvd_trans hk h)
theorem sf_mul {a b : Nat} (ha : Sqfree a) (hb : Sqfree b) (hc : Nat.Coprime a b) :
    Sqfree (a*b) := by
  intro k h
  have hd : k ∣ a*b := Nat.dvd_trans (Nat.dvd_mul_right k k) h
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
  have huc : Nat.Coprime u b := hc.coprime_dvd_left hu
  have hvc : Nat.Coprime v a := hc.symm.coprime_dvd_left hv
  have huu : u*u ∣ a*b := Nat.dvd_trans
    (Nat.mul_dvd_mul (show u ∣ k from he ▸ Nat.dvd_mul_right u v)
      (show u ∣ k from he ▸ Nat.dvd_mul_right u v)) h
  have hvv : v*v ∣ a*b := Nat.dvd_trans
    (Nat.mul_dvd_mul (show v ∣ k from he ▸ Nat.dvd_mul_left v u)
      (show v ∣ k from he ▸ Nat.dvd_mul_left v u)) h
  have hua : u*u ∣ a := (Nat.coprime_mul_iff_left.mpr ⟨huc,huc⟩).dvd_of_dvd_mul_right huu
  have hvb : v*v ∣ b := (Nat.coprime_mul_iff_left.mpr ⟨hvc,hvc⟩).dvd_of_dvd_mul_left hvv
  simpa [ha u hua,hb v hvb] using he.symm

theorem squarefree_two : Sqfree 2 := by
  intro k hk
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hk
  by_cases h : 2 ≤ k
  · have hh := Nat.mul_le_mul h h
    omega
  · have hne : k ≠ 0 := by
      intro he; simp [he] at hk
    omega

theorem core_sq {d : Nat} (hs : Sqfree d) : Sqfree (core d) :=
  sq_of_dvd (core_dvd d) hs

theorem core_odd {d : Nat} (hs : Sqfree d) : core d % 2 = 1 := by
  by_cases h : d%2=0
  · by_cases hc : core d % 2=0
    · have h4 : 2*2 ∣ d := by
        refine ⟨core d / 2, ?_⟩
        have he := core_even_eq h
        omega
      have hbad := hs 2 h4
      omega
    · omega
  · have ho : d%2=1 := by omega
    rw [core_odd_eq ho]
    exact ho

theorem coprime_two {d : Nat} (h : d%2=1) : Nat.Coprime 2 d := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec, h]
  simp

theorem Int_mod_eq_dvd {x a : Int} {d : Nat} :
    InClass a d x ↔ (d : Int) ∣ x-a := by
  unfold InClass
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩

theorem int_combine {x a : Int} {d : Nat} (hd : d%2=1)
    (h1 : InClass a d x) (h2 : InClass a 2 x) :
    InClass a (2*d) x := by
  have hD := Int_mod_eq_dvd.mp h1
  have h2D := Int_mod_eq_dvd.mp h2
  have hd' : d ∣ (x-a).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hD)
  have h2' : 2 ∣ (x-a).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h2D)
  have hh := (coprime_two hd).mul_dvd_of_dvd_of_dvd h2' hd'
  exact Int_mod_eq_dvd.mpr (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hh))

def Admissible (s : Family) (eps : Int) : Prop :=
  (eps=0 ∨ eps=1) ∧ (s.mem 2 → s.a 2 % 2 ≠ eps)
def Active (s : Family) (eps : Int) (d : Nat) : Prop :=
  s.mem d ∧ (d%2=1 ∨ s.a d % 2 = eps)

def NoTwo (s : Family) : Prop := ∀ x, ¬ Hit s 2 x
def Dup (s : Family) (eps : Int) (c : Nat) : Prop :=
  Active s eps c ∧ Active s eps (2*c)
def Edge (s : Family) (eps : Int) (d e : Nat) : Prop :=
  Active s eps d ∧ Active s eps e ∧ d≠e ∧
  Nat.gcd (core d) (core e) = 3 ∧ s.a d % 3 = s.a e % 3
def Incident (s : Family) (eps : Int) (d : Nat) : Prop :=
  ∃ e, Edge s eps d e
def R1 (s : Family) (eps : Int) : Prop :=
  ∀ c, c%2=1 → Dup s eps c → ¬ (Incident s eps c ∧ Incident s eps (2*c))
def R2 (s : Family) (eps : Int) : Prop :=
  ∀ d, Incident s eps d → ∀ c, c%2=1 → Dup s eps c →
    1 < Nat.gcd (core d) c
def H (s : Family) : Prop :=
  NoTwo s ∧ ∃ eps, Admissible s eps ∧ R1 s eps ∧ R2 s eps

def Double (s : Family) (eps : Int) (d : Nat) : Prop :=
  Incident s eps d ∨
    (d%2=0 ∧ Active s eps (core d) ∧ ¬ Incident s eps (core d))

theorem admissible_exists (s : Family) : ∃ eps, Admissible s eps := by
  by_cases h : s.a 2%2=0
  · exact ⟨1, Or.inr rfl, fun _ => by omega⟩
  · exact ⟨0, Or.inl rfl, fun _ => h⟩

theorem active_not_two {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) : d ≠ 2 := by
  intro h; subst d
  rcases hd.2 with h | h
  · omega
  · exact had.2 hd.1 h

theorem core_gt {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) : 1 < core d := by
  have hgt := s.gt d hd.1
  have hn := active_not_two had hd
  by_cases h : d%2=0
  · have he := core_even_eq h; omega
  · rw [core_odd_eq (by omega)]
    exact hgt

theorem inc_active {s : Family} {eps : Int} {d : Nat}
    (h : Incident s eps d) : Active s eps d := by
  obtain ⟨e,he⟩ := h
  exact he.1

theorem inc_three {s : Family} {eps : Int} {d : Nat}
    (h : Incident s eps d) : 3 ∣ core d := by
  obtain ⟨e,he⟩ := h
  exact he.2.2.2.1 ▸ Nat.gcd_dvd_left (core d) (core e)

theorem even_active_gcd {s : Family} {eps : Int} {d e : Nat}
    (hd : Active s eps d) (he : Active s eps e)
    (hD : d%2=0) (hE : e%2=0) (hne : d≠e) (h2 : NoTwo s) :
    1 < Nat.gcd (core d) (core e) := by
  have hg0 : 0 < Nat.gcd (core d) (core e) := by
    have hdgt := s.gt d hd.1
    have hc := core_even_eq hD
    exact Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hg : Nat.gcd (core d) (core e) = 1
  · have hgd : Nat.gcd d e = 2 := by
      calc
        Nat.gcd d e = Nat.gcd (2*core d) (2*core e) :=
          by
            calc
              Nat.gcd d e = Nat.gcd (2*core d) e := congrArg (fun t => Nat.gcd t e) (core_even_eq hD)
              _ = Nat.gcd (2*core d) (2*core e) := congrArg (Nat.gcd (2*core d)) (core_even_eq hE)
        _ = 2 := by rw [Nat.gcd_mul_left,hg]
    have hda : s.a d % 2 = eps := hd.2.resolve_left (by omega)
    have hea : s.a e % 2 = eps := he.2.resolve_left (by omega)
    obtain ⟨x,hx⟩ := (hit_iff s 2).mpr ⟨d,e,hd.1,he.1,hne,hgd,hda.trans hea.symm⟩
    exact False.elim (h2 x hx)
  · omega

theorem dup_pairwise {s : Family} {eps : Int} {c e : Nat}
    (had : Admissible s eps) (h2 : NoTwo s)
    (hc : Dup s eps c) (he : Dup s eps e) :
    1 < Nat.gcd c e := by
  by_cases h : c=e
  · subst e
    simpa [core_twice] using core_gt had hc.2
  · have hh := even_active_gcd hc.2 he.2 (by omega) (by omega) (by omega) h2
    simpa [core_twice] using hh

theorem choices_of_dup {s : Family} {eps : Int} {c : Nat}
    (hc : c%2=1) (hd : Dup s eps c) (hr : R1 s eps) :
    (Double s eps c ∧ ¬Double s eps (2*c)) ∨
      (Double s eps (2*c) ∧ ¬Double s eps c) := by
  have h0 : (2*c)%2=0 := by omega
  by_cases hi : Incident s eps c
  · have h' : ¬ Incident s eps (2*c) := fun h => hr c hc hd ⟨hi,h⟩
    simp [Double, hi, h', hc, h0, core_twice]
  · simp [Double, hi, hc, h0, core_twice, hd.1]

theorem double_pairwise {s : Family} {eps : Int} {d e : Nat}
    (had : Admissible s eps) (h2 : NoTwo s) (hr2 : R2 s eps)
    (hd : Active s eps d) (he : Active s eps e)
    (hD : Double s eps d) (hE : Double s eps e) :
    1 < Nat.gcd (core d) (core e) := by
  rcases hD with hD|hD <;> rcases hE with hE|hE
  · have hh := Nat.dvd_gcd (inc_three hD) (inc_three hE)
    have hg : 0 < Nat.gcd (core d) (core e) :=
      Nat.gcd_pos_of_pos_left _ (by have := core_gt had hd; omega)
    have h3 := Nat.le_of_dvd hg hh
    omega
  · exact hr2 d hD (core e) (core_odd (s.sq e he.1))
      ⟨hE.2.1, core_even_eq hE.1 ▸ he⟩
  · rw [Nat.gcd_comm]
    exact hr2 e hE (core d) (core_odd (s.sq d hd.1))
      ⟨hD.2.1, core_even_eq hD.1 ▸ hd⟩
  · exact dup_pairwise had h2
      ⟨hD.2.1, core_even_eq hD.1 ▸ hd⟩
      ⟨hE.2.1, core_even_eq hE.1 ▸ he⟩


noncomputable def liftMod (s : Family) (eps : Int) (d : Nat) : Nat := by
  classical
  exact if Double s eps d then 2*core d else core d

def liftRes (s : Family) (eps : Int) (d : Nat) : Int :=
  if s.a d % 2 = eps then s.a d else s.a d + core d

theorem lift_core {s : Family} {eps : Int} {d : Nat} (hd : Active s eps d) :
    core (liftMod s eps d) = core d := by
  classical
  by_cases h : Double s eps d
  · simp [liftMod, h, core_twice]
  · simp [liftMod, h, core_odd_eq (core_odd (s.sq d hd.1))]

theorem lift_gt {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) : 1 < liftMod s eps d := by
  classical
  have hc := core_gt had hd
  by_cases h : Double s eps d
  · simp [liftMod, h]; omega
  · simp [liftMod, h, hc]

theorem lift_ne_two {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) : liftMod s eps d ≠ 2 := by
  classical
  have hc := core_gt had hd
  have ho := core_odd (s.sq d hd.1)
  by_cases h : Double s eps d
  · simp [liftMod, h]; omega
  · simp [liftMod, h]; omega

theorem lift_sq {s : Family} {eps : Int} {d : Nat}
    (hd : Active s eps d) : Sqfree (liftMod s eps d) := by
  classical
  have hs := core_sq (s.sq d hd.1)
  by_cases h : Double s eps d
  · simpa [liftMod, h] using sf_mul squarefree_two hs (coprime_two (core_odd (s.sq d hd.1)))
  · simpa [liftMod,h] using hs

theorem lift_bound (s : Family) (eps : Int) (d : Nat) : liftMod s eps d ≤ 2*d := by
  classical
  have hc : core d ≤ d := by
    unfold core; split
    · exact Nat.div_le_self _ _
    · omega
  by_cases h : Double s eps d <;> simp [liftMod,h] <;> omega

theorem lift_injective {s : Family} {eps : Int} {d e : Nat}
    (hr : R1 s eps) (hd : Active s eps d) (he : Active s eps e)
    (h : liftMod s eps d = liftMod s eps e) : d=e := by
  classical
  have hc : core d = core e := (lift_core hd).symm.trans
    ((congrArg core h).trans (lift_core he))
  by_cases hD : d%2=0 <;> by_cases hE : e%2=0
  · have h1 := core_even_eq hD
    have h2 := core_even_eq hE
    omega
  · have heo : e%2=1 := by omega
    have h1 := core_even_eq hD
    have h2 := core_odd_eq heo
    have hde : d=2*e := by omega
    subst d
    have hdup : Dup s eps e := ⟨he,hd⟩
    rcases choices_of_dup heo hdup hr with hch|hch
    · simp [liftMod,hch.1,hch.2,core_twice,core_odd_eq heo] at h
      omega
    · simp [liftMod,hch.1,hch.2,core_twice,core_odd_eq heo] at h
      omega
  · have hdo : d%2=1 := by omega
    have h1 := core_odd_eq hdo
    have h2 := core_even_eq hE
    have hde : e=2*d := by omega
    subst e
    have hdup : Dup s eps d := ⟨hd,he⟩
    rcases choices_of_dup hdo hdup hr with hch|hch
    · simp [liftMod,hch.1,hch.2,core_twice,core_odd_eq hdo] at h
      omega
    · simp [liftMod,hch.1,hch.2,core_twice,core_odd_eq hdo] at h
      omega
  · simpa [core_odd_eq (show d%2=1 by omega), core_odd_eq (show e%2=1 by omega)] using hc

theorem liftRes_core (s : Family) (eps : Int) (d : Nat) :
    InClass (s.a d) (core d) (liftRes s eps d) := by
  unfold liftRes InClass
  split
  · rfl
  · rw [Int.add_emod]
    simp

theorem liftRes_parity {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) : liftRes s eps d % 2 = eps := by
  have ho := core_odd (s.sq d hd.1)
  have ho' : (core d : Int)%2=1 := by omega
  unfold liftRes
  split
  · assumption
  · rw [Int.add_emod,ho']
    rcases had.1 with rfl|rfl <;> omega

theorem lift_class {s : Family} {eps x : Int} {d : Nat}
    (had : Admissible s eps) (hd : Active s eps d) (hx : x%2=eps)
    (h : InClass (s.a d) d x) : InClass (liftRes s eps d) (liftMod s eps d) x := by
  classical
  have hp := liftRes_parity had hd
  have hcore := restrict (core_dvd d) h
  have hh : InClass (liftRes s eps d) (core d) x :=
    hcore.trans (liftRes_core s eps d).symm
  by_cases hl : Double s eps d
  · rw [show liftMod s eps d=2*core d by simp [liftMod,hl]]
    exact int_combine (core_odd (s.sq d hd.1)) hh (hx.trans hp.symm)
  · simpa [liftMod,hl] using hh

def LiftWitness (s : Family) (eps : Int) (m : Nat) : Prop :=
  ∃ d, Active s eps d ∧ liftMod s eps d=m

noncomputable def liftA (s : Family) (eps : Int) (m : Nat) : Int := by
  classical
  exact if m=2 then 1-eps
    else if h : LiftWitness s eps m then liftRes s eps (Classical.choose h) else 0

theorem liftA_eq {s : Family} {eps : Int} {d : Nat}
    (had : Admissible s eps) (hr : R1 s eps) (hd : Active s eps d) :
    liftA s eps (liftMod s eps d) = liftRes s eps d := by
  classical
  have hn := lift_ne_two had hd
  have hw : LiftWitness s eps (liftMod s eps d) := ⟨d,hd,rfl⟩
  simp only [liftA, if_neg hn, dif_pos hw]
  have hspec := Classical.choose_spec hw
  have he := lift_injective hr hspec.1 hd hspec.2
  rw [he]

noncomputable def recolored (s : Family) (eps : Int) (had : Admissible s eps) : Family where
  mem := fun m => m=2 ∨ LiftWitness s eps m
  a := liftA s eps
  finite := by
    obtain ⟨N,hN⟩ := s.finite
    refine ⟨2*N+2, ?_⟩
    intro m hm
    rcases hm with rfl|⟨d,hd,rfl⟩
    · omega
    · have h1 := lift_bound s eps d
      have h2 := hN d hd.1
      omega
  gt := by
    intro m hm
    rcases hm with rfl|⟨d,hd,rfl⟩
    · decide
    · exact lift_gt had hd
  sq := by
    intro m hm
    rcases hm with rfl|⟨d,hd,rfl⟩
    · exact squarefree_two
    · exact lift_sq hd

theorem recolored_covers {s : Family} {eps : Int} (had : Admissible s eps)
    (hr : R1 s eps) (hc : Covers s) : Covers (recolored s eps had) := by
  intro x
  by_cases hx : x%2=eps
  · obtain ⟨d,hd,hclass⟩ := hc x
    have hactive : Active s eps d := by
      refine ⟨hd,?_⟩
      by_cases h : d%2=0
      · right
        have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
        have hh := restrict hd2 hclass
        exact hh.symm.trans hx
      · left; omega
    refine ⟨liftMod s eps d, Or.inr ⟨d,hactive,rfl⟩,?_⟩
    change InClass (liftA s eps (liftMod s eps d)) (liftMod s eps d) x
    rw [liftA_eq had hr hactive]
    exact lift_class had hactive hx hclass
  · refine ⟨2, Or.inl rfl,?_⟩
    change InClass (liftA s eps 2) 2 x
    unfold InClass
    have h1 : liftA s eps 2=1-eps := by classical simp [liftA]
    rw [h1]
    rcases had.1 with rfl|rfl <;> omega


theorem core_dvd_lift (s : Family) (eps : Int) (d : Nat) :
    core d ∣ liftMod s eps d := by
  classical
  by_cases h : Double s eps d
  · simp [liftMod,h,Nat.dvd_mul_left]
  · simp [liftMod,h]

theorem lift_even {s : Family} {eps : Int} {d : Nat}
    (hd : Active s eps d) (h : 2 ∣ liftMod s eps d) : Double s eps d := by
  classical
  by_cases hn : Double s eps d
  · exact hn
  · have hh : 2 ∣ core d := by simpa [liftMod,hn] using h
    have hz := Nat.mod_eq_zero_of_dvd hh
    have ho := core_odd (s.sq d hd.1)
    omega

theorem lift_three {s : Family} {eps : Int} {d : Nat}
    (h : 3 ∣ liftMod s eps d) : 3 ∣ core d := by
  classical
  by_cases hn : Double s eps d
  · have hh : 3 ∣ 2*core d := by simpa [liftMod,hn] using h
    exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hh
  · simpa [liftMod,hn] using h

theorem lifts_no_gcd_two {s : Family} {eps : Int} {d e : Nat}
    (had : Admissible s eps) (h2 : NoTwo s) (hr2 : R2 s eps)
    (hd : Active s eps d) (he : Active s eps e) :
    Nat.gcd (liftMod s eps d) (liftMod s eps e) ≠ 2 := by
  classical
  intro hh
  have hd2 : 2 ∣ liftMod s eps d := hh ▸ Nat.gcd_dvd_left _ _
  have he2 : 2 ∣ liftMod s eps e := hh ▸ Nat.gcd_dvd_right _ _
  have hD := lift_even hd hd2
  have hE := lift_even he he2
  have hg := double_pairwise had h2 hr2 hd he hD hE
  simp [liftMod,hD,hE,Nat.gcd_mul_left] at hh
  omega

theorem gcd_core_three {s : Family} {eps : Int} {d e : Nat}
    (hg : Nat.gcd (liftMod s eps d) (liftMod s eps e)=3) :
    Nat.gcd (core d) (core e)=3 := by
  have h3d : 3 ∣ liftMod s eps d := hg ▸ Nat.gcd_dvd_left _ _
  have h3e : 3 ∣ liftMod s eps e := hg ▸ Nat.gcd_dvd_right _ _
  have hl := Nat.dvd_gcd (lift_three h3d) (lift_three h3e)
  have hr := Nat.dvd_trans (Nat.gcd_dvd_gcd_of_dvd_left (core e) (core_dvd_lift s eps d))
    (Nat.gcd_dvd_gcd_of_dvd_right (liftMod s eps d) (core_dvd_lift s eps e))
  rw [hg] at hr
  exact Nat.dvd_antisymm hr hl

theorem lifts_three_separate {s : Family} {eps : Int} {d e : Nat}
    (hd : Active s eps d) (he : Active s eps e) (hne : d ≠ e)
    (hg : Nat.gcd (liftMod s eps d) (liftMod s eps e)=3) :
    liftRes s eps d % 3 ≠ liftRes s eps e % 3 := by
  classical
  intro hres
  have hc := gcd_core_three hg
  have h3d : 3 ∣ core d := hc ▸ Nat.gcd_dvd_left _ _
  have h3e : 3 ∣ core e := hc ▸ Nat.gcd_dvd_right _ _
  have hrd := restrict h3d (liftRes_core s eps d)
  have hre := restrict h3e (liftRes_core s eps e)
  have hres' : s.a d % 3 = s.a e % 3 := hrd.symm.trans (hres.trans hre)
  have hI : Incident s eps d := ⟨e,hd,he,hne,hc,hres'⟩
  have hJ : Incident s eps e :=
    ⟨d,he,hd,Ne.symm hne,(Nat.gcd_comm _ _).trans hc,hres'.symm⟩
  simp [liftMod,show Double s eps d from Or.inl hI,
    show Double s eps e from Or.inl hJ,Nat.gcd_mul_left] at hg
  omega

theorem recolored_clean {s : Family} {eps : Int}
    (had : Admissible s eps) (h2 : NoTwo s) (hr1 : R1 s eps) (hr2 : R2 s eps) :
    Clean (recolored s eps had) := by
  classical
  let t := recolored s eps had
  have no2 : ¬ ∃ x, Hit t 2 x := by
    intro h
    obtain ⟨m,n,hm,hn,hne,hg,ha⟩ := (hit_iff t 2).mp h
    change m=2 ∨ LiftWitness s eps m at hm
    change n=2 ∨ LiftWitness s eps n at hn
    change liftA s eps m % 2 = liftA s eps n % 2 at ha
    rcases hm with rfl|⟨d,hd,rfl⟩ <;> rcases hn with rfl|⟨e,he,rfl⟩
    · exact hne rfl
    · rw [show liftA s eps 2=1-eps by simp [liftA], liftA_eq had hr1 he, liftRes_parity had he] at ha
      rcases had.1 with rfl|rfl <;> omega
    · rw [show liftA s eps 2=1-eps by simp [liftA], liftA_eq had hr1 hd, liftRes_parity had hd] at ha
      rcases had.1 with rfl|rfl <;> omega
    · exact lifts_no_gcd_two had h2 hr2 hd he hg
  have no3 : ¬ ∃ x, Hit t 3 x := by
    intro h
    obtain ⟨m,n,hm,hn,hne,hg,ha⟩ := (hit_iff t 3).mp h
    change m=2 ∨ LiftWitness s eps m at hm
    change n=2 ∨ LiftWitness s eps n at hn
    change liftA s eps m % 3 = liftA s eps n % 3 at ha
    rcases hm with rfl|⟨d,hd,rfl⟩ <;> rcases hn with rfl|⟨e,he,rfl⟩
    · exact hne rfl
    · have hh : 3 ∣ 2 := hg ▸ Nat.gcd_dvd_left _ _
      exact (by decide : ¬ 3 ∣ 2) hh
    · have hh : 3 ∣ 2 := hg ▸ Nat.gcd_dvd_right _ _
      exact (by decide : ¬ 3 ∣ 2) hh
    · have hn' : d ≠ e := by
        intro hh
        subst e
        exact hne rfl
      rw [liftA_eq had hr1 hd, liftA_eq had hr1 he] at ha
      exact lifts_three_separate hd he hn' hg ha
  intro x h
  rcases h with h|h
  · exact no2 ⟨x,h⟩
  · exact no3 ⟨x,h⟩

theorem no_cover_of_H (q3 : Target) (s : Family) (hh : H s) : ¬ Covers s := by
  intro hc
  obtain ⟨h2,eps,had,hr1,hr2⟩ := hh
  have cov := recolored_covers had hr1 hc
  have clean := recolored_clean had h2 hr1 hr2
  obtain ⟨x,hx⟩ := q3 (recolored s eps had) cov
  exact clean x hx

theorem clean_inc_even {s : Family} {eps : Int} {d : Nat}
    (h : Clean s) (hi : Incident s eps d) : d%2=0 := by
  obtain ⟨e,hd,he,hne,hg,hres⟩ := hi
  by_cases hn : d%2=0
  · exact hn
  · exfalso
    have h3d : 3 ∣ core d := hg ▸ Nat.gcd_dvd_left _ _
    have h3e : 3 ∣ core e := hg ▸ Nat.gcd_dvd_right _ _
    have hl : 3 ∣ Nat.gcd d e := Nat.dvd_gcd
      (Nat.dvd_trans h3d (core_dvd d)) (Nat.dvd_trans h3e (core_dvd e))
    have hr := Nat.dvd_trans (Nat.gcd_dvd_gcd_of_dvd_left e (d_dvd_twice_core d))
      (Nat.gcd_dvd_gcd_of_dvd_right (2*core d) (d_dvd_twice_core e))
    rw [Nat.gcd_mul_left,hg] at hr
    have hh : Nat.gcd d e ≤ 6 := Nat.le_of_dvd (by decide) hr
    have hz := Nat.mod_eq_zero_of_dvd hl
    have hpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by have hgt := s.gt d hd.1; omega)
    have hcase : Nat.gcd d e=3 ∨ Nat.gcd d e=6 := by omega
    rcases hcase with h3|h6
    · exact h.separate hd.1 he.1 hne h3 (Or.inr rfl) hres
    · have h6d : 6 ∣ d := h6 ▸ Nat.gcd_dvd_left d e
      have h2d := Nat.dvd_trans (by decide : 2 ∣ 6) h6d
      exact hn (Nat.mod_eq_zero_of_dvd h2d)

theorem clean_implies_H (s : Family) (h : Clean s) : H s := by
  have h2 : NoTwo s := fun x hx => h x (Or.inl hx)
  obtain ⟨eps,had⟩ := admissible_exists s
  refine ⟨h2,eps,had,?_,?_⟩
  · intro c hc _ hi
    have h0 := clean_inc_even h hi.1
    omega
  · intro d hi c hc hdup
    have hd := inc_active hi
    have hn := clean_inc_even h hi
    by_cases he : d=2*c
    · subst d
      rw [core_twice,Nat.gcd_self]
      simpa [core_twice] using core_gt had hdup.2
    · have he' := even_active_gcd hd hdup.2 hn (by omega) he h2
      simpa [core_twice] using he'

theorem odd_implies_H (s : Family) (ho : ∀ d, s.mem d → d%2=1) : H s := by
  have h2 : NoTwo s := by
    intro x hx
    obtain ⟨d,e,hd,he,hne,hg,hx,hy⟩ := hx
    have hd2 : 2 ∣ d := hg ▸ Nat.gcd_dvd_left _ _
    have hz := Nat.mod_eq_zero_of_dvd hd2
    have hh := ho d hd
    omega
  refine ⟨h2,0,⟨Or.inl rfl,?_⟩,?_,?_⟩
  · intro hd
    have := ho 2 hd
    omega
  · intro c _ hdup
    have := ho (2*c) hdup.2.1
    omega
  · intro d _ c _ hdup
    have := ho (2*c) hdup.2.1
    omega

theorem squarefree_odd_no_cover (q3 : Target) (s : Family)
    (ho : ∀ d, s.mem d → d%2=1) : ¬ Covers s :=
  no_cover_of_H q3 s (odd_implies_H s ho)

#print axioms no_cover_of_H
#print axioms clean_implies_H
#print axioms squarefree_odd_no_cover


-- The inclusions are strict as predicates on finite square-free families;
-- these small examples are not covers.
private theorem sf_small (m : Nat) (hm : 0<m ∧ m≤30)
    (h : ∀ k : Fin 6, k.val*k.val ∣ m → k.val=1) : Sqfree m := by
  intro k hk
  have hle := Nat.le_of_dvd hm.1 hk
  have hlt : k<6 := by
    by_cases h' : k<6
    · exact h'
    · have h6 : 6 ≤ k := by omega
      have hh := Nat.mul_le_mul h6 h6
      omega
  exact h ⟨k,hlt⟩ hk

def oddExample : Family where
  mem := fun d => d=3 ∨ d=15
  a := fun _ => 0
  finite := ⟨15, by intro d hd; rcases hd with rfl|rfl <;> decide⟩
  gt := by intro d hd; rcases hd with rfl|rfl <;> decide
  sq := by
    intro d hd
    rcases hd with rfl|rfl
    · exact sf_small 3 (by decide) (by decide)
    · exact sf_small 15 (by decide) (by decide)

theorem H_not_clean : ∃ s : Family, H s ∧ ¬Clean s := by
  refine ⟨oddExample, odd_implies_H oddExample ?_, ?_⟩
  · intro d hd
    rcases hd with rfl|rfl <;> decide
  · intro h
    apply h 0
    right
    exact ⟨3,15,Or.inl rfl,Or.inr rfl,by decide,by decide,rfl,rfl⟩

def duplicateExample : Family where
  mem := fun d => d=2 ∨ d=15 ∨ d=21 ∨ d=30
  a := fun d => if d=2 then 0 else if d=30 then 5 else 2
  finite := ⟨30, by intro d hd; rcases hd with rfl|rfl|rfl|rfl <;> decide⟩
  gt := by intro d hd; rcases hd with rfl|rfl|rfl|rfl <;> decide
  sq := by
    intro d hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact squarefree_two
    · exact sf_small 15 (by decide) (by decide)
    · exact sf_small 21 (by decide) (by decide)
    · exact sf_small 30 (by decide) (by decide)

theorem noTwo_not_H : ∃ s : Family, NoTwo s ∧ ¬H s := by
  refine ⟨duplicateExample,?_,?_⟩
  · intro x hx
    obtain ⟨d,e,hd,he,hne,hg,hx,hy⟩ := hx
    change d=2 ∨ d=15 ∨ d=21 ∨ d=30 at hd
    change e=2 ∨ e=15 ∨ e=21 ∨ e=30 at he
    rcases hd with rfl|rfl|rfl|rfl <;> rcases he with rfl|rfl|rfl|rfl <;>
      simp [duplicateExample,InClass] at * <;> omega
  · intro hh
    obtain ⟨_,eps,had,hr,_⟩ := hh
    have hm : duplicateExample.mem 2 := Or.inl rfl
    have hn := had.2 hm
    have h1 : eps=1 := by
      have h0 : duplicateExample.a 2 % 2 = 0 := by decide
      rw [h0] at hn
      rcases had.1 with h|h <;> omega
    subst eps
    have hdup : Dup duplicateExample 1 15 :=
      ⟨⟨Or.inr (Or.inl rfl),Or.inl rfl⟩,
       ⟨Or.inr (Or.inr (Or.inr rfl)),Or.inr rfl⟩⟩
    apply hr 15 (by decide) hdup
    constructor
    · refine ⟨21,hdup.1,?_,by decide,by decide,by decide⟩
      exact ⟨Or.inr (Or.inr (Or.inl rfl)),Or.inl rfl⟩
    · refine ⟨21,hdup.2,?_,by decide,by decide,by decide⟩
      exact ⟨Or.inr (Or.inr (Or.inl rfl)),Or.inl rfl⟩

#print axioms H_not_clean
#print axioms noTwo_not_H

theorem H_target_iff : (∀ s, H s → ¬ Covers s) ↔ Target := by
  constructor
  · intro hh s hc
    classical
    by_cases hhit : ∃ x, Hit s 2 x ∨ Hit s 3 x
    · exact hhit
    · have hclean : Clean s := fun x hx => hhit ⟨x,hx⟩
      exact False.elim (hh s (clean_implies_H s hclean) hc)
  · intro ht
    exact no_cover_of_H ht

#print axioms H_target_iff

end NDCSGeneral.Q3.Parity
