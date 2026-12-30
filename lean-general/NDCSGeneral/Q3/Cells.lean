import NDCSGeneral.Q3.Projection

namespace NDCSGeneral.Q3

def Outside (u : Nat) := Ordinary u ∧ ¬5 ∣ u

/-- Survive the two shared exclusions and any actual ternary loss.
Digits are represented by integers, with equality taken modulo 3 or 5. -/
def Survives (s : Family) (b r c : Int) :=
  Row s r ∧ c % 5 ≠ s.a 5 % 5 ∧ c % 5 ≠ s.a 10 % 5 ∧
  (Slot s b r 3 5 → c % 5 ≠ s.a 15 % 5) ∧ (Slot s b r 6 5 → c % 5 ≠ s.a 30 % 5)

def cellTags : List Nat := [1,3,5,10,15,30]

def CellUse (s : Family) (b r c : Int) (j u : Nat) :=
  Outside u ∧ j ∈ cellTags ∧ s.mem (j*u) ∧
    (2 ∣ j → s.a (j*u) % 2 = b % 2) ∧ (3 ∣ j → s.a (j*u) % 3 = r % 3) ∧
    (5 ∣ j → s.a (j*u) % 5 = c % 5)

variable {s : Family} {b r c z : Int} {t u v j N : Nat}

theorem AtFive.slot (h : AtFive s b) (r : Int) : Slot s b r 2 5 :=
  ⟨h.2.1,fun _ => h.2.2.1,fun h => by omega⟩

theorem AtFive.good (h : AtFive s b) (cl : Clean s) (hb : Parity s b) (hr : Row s r) :
    Good s b r :=
  ⟨hb,hr,fun hs => ac cl leaf5.ordinary (h.slot r) hs (by decide)⟩

theorem AtFive.even (h : AtFive s b) (cl : Clean s)
    (hs : Slot s b r 2 t ∨ Slot s b r 6 t) : 5 ∣ t :=
  leaf5.dvd_of_gcd (hs.elim (aa cl leaf5.ordinary (h.slot r)) (ac cl leaf5.ordinary (h.slot r)))

theorem five_lift (N : Nat) (c y : Int) :
    ∃ x : Int, x % 5 = c % 5 ∧ ∀ u, u ≤ N → Outside u → InClass y u x := by
  let f (p : Nat) := if p = 5 then c else y
  obtain ⟨x,hx⟩ := grid_lift (primes 5 (N+5)) (primes_nodup _ _)
    (fun _ h => (primes_mem.mp h).2.2) (fun p => residue (f p) p)
  have he (p : Nat) (hp : Leaf p) (le : p ≤ N+5) : InClass (f p) p x := by
    have eq := hx p (primes_mem.mpr ⟨le,hp.1,hp.ordinary.1,hp.2⟩)
    have pos := hp.1
    have nonneg := Int.emod_nonneg (f p) (by omega : (p : Int) ≠ 0)
    simpa [InClass,residue,Int.ofNat_toNat,Int.max_eq_left nonneg] using eq
  refine ⟨x,he 5 leaf5 (by omega),?_⟩
  intro u le ho
  apply (tuple_iff ho.1 _ _).mpr
  intro p hp hd
  have ne : p ≠ 5 := by rintro rfl; exact ho.2 hd
  have pl := Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one ho.1.1) hd
  simpa [f,ne] using he p hp (by omega)

theorem survives_ne (h : Survives s b r c) (hk : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)
    (hs : Slot s b r j 5) : c % 5 ≠ s.a (j*5) % 5 := by
  rcases hk with rfl|rfl|rfl|rfl
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1 hs
  exact h.2.2.2.2 hs

/-- Literal residual model after retaining one cell. No assumption on
whether the two ternary singleton classes really delete different cells. -/
theorem cell_cover (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (sur : Survives s b r c) (y : Int) :
    ∃ j u, j ∈ cellTags ∧ u ≤ N ∧ CellUse s b r c j u ∧ InClass (s.a (j*u)) u y := by
  obtain ⟨x,hx,lift⟩ := five_lift N c y
  obtain ⟨k,t,hk,ht,hs,hy⟩ := slice_covers cov (h.good cl hb sur.1) x
  have le := Slot.le lim hs
  by_cases hd : 5 ∣ t
  · obtain ⟨u,rfl⟩ := hd
    have dv := Nat.dvd_mul_left u 5
    have he : s.a (k*(5*u)) % 5 = c % 5 :=
      Eq.trans (Eq.symm (restrict (Nat.dvd_mul_right 5 u) hy)) hx
    have ne : u ≠ 1 := by
      intro e
      subst u
      exact survives_ne sur hk hs he.symm
    have gt := ht.1
    have ho : Outside u :=
      ⟨⟨by omega,fun a ha => ht.2.1 a (Nat.dvd_trans ha dv),
        fun e => ht.2.2.1 (Nat.dvd_trans e dv),fun e => ht.2.2.2 (Nat.dvd_trans e dv)⟩,
        fun e => absurd (ht.2.1 5 (Nat.mul_dvd_mul_left 5 e)) (by decide)⟩
    have hu : u ≤ N := by omega
    have st : k*5 ∈ cellTags := by rcases hk with rfl|rfl|rfl|rfl <;> decide
    refine ⟨k*5,u,st,hu,⟨ho,st,?_,?_,?_,?_⟩,?_⟩
    · rw [Nat.mul_assoc]; exact hs.1
    · rw [Nat.mul_assoc]; exact fun hd => hs.2.1 (by omega)
    · rw [Nat.mul_assoc]; exact fun hd => hs.2.2 (by omega)
    · rw [Nat.mul_assoc]; exact fun _ => he
    rw [Nat.mul_assoc]
    exact Eq.trans (Eq.symm (lift u hu ho)) (restrict dv hy)
  have hn : k ≠ 2 := by rintro rfl; exact hd (h.even cl (.inl hs))
  have hn' : k ≠ 6 := by rintro rfl; exact hd (h.even cl (.inr hs))
  have st : k ∈ cellTags := by simp [cellTags]; omega
  have ho : Outside t := ⟨ht,hd⟩
  exact ⟨k,t,st,le,⟨ho,st,hs.1,hs.2.1,hs.2.2,fun h => by omega⟩,
    Eq.trans (Eq.symm (lift t le ho)) hy⟩

theorem cell_charge (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (lim : Bound s N) (sur : Survives s b r c) {τ : Nat → Nat}
    (hv : Sieve.valid τ (primes 7 N)) :
    Sieve.den τ (primes 7 N) ≤ Sieve.price (entries cellTags N) requires τ (primes 7 N)
      (fun i => CellUse s b r c i.1 i.2) := by
  apply Sieve.cover_price _ _ _ (fun i => residue (s.a (i.1*i.2))) (primes_nodup 7 N) hv
  apply project_grid (d := Prod.snd) (a := fun i => s.a (i.1*i.2))
  · intro y
    obtain ⟨j,u,hj,hu,hs,hy⟩ := cell_cover cov cl hb h lim sur y
    exact ⟨(j,u),entries_mem.mpr ⟨hj,hu⟩,hs,hy⟩
  rintro ⟨j,u⟩ hi hs
  have ho : Outside u := hs.1
  obtain ⟨p,hp,hd⟩ := atom_factor ho.1.1
  have le := Nat.le_trans (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one ho.1.1) hd)
    (entries_mem.mp hi).2
  have ge := (hp.leaf ho.1 hd).1
  have h5 : p ≠ 5 := by rintro rfl; exact ho.2 hd
  have h6 : p ≠ 6 := by rintro rfl; exact ho.1.2.2.1 (Nat.dvd_trans (by decide) hd)
  exact ⟨p,primes_mem.mpr ⟨le,by omega,hp⟩,hd⟩


theorem cell_ternary_unique {c' : Int}
    (h : CellUse s b r c j u) (g : CellUse s b z c' j u) (hj : 3 ∣ j) :
    r % 3 = z % 3 := (h.2.2.2.2.1 hj).symm.trans (g.2.2.2.2.1 hj)

theorem cell_column_unique {c' : Int}
    (h : CellUse s b r c j u) (g : CellUse s b z c' j u) (hj : 5 ∣ j) :
    c % 5 = c' % 5 := (h.2.2.2.2.2 hj).symm.trans (g.2.2.2.2.2 hj)

theorem row_meets (cl : Clean s) (h : Slot s b r 3 u) (ho : Outside u)
    (g : Slot s b r 3 (5*v) ∨ Slot s b r 6 (5*v)) : Nat.gcd u v ≠ 1 := by
  have ne : Nat.gcd u (5*v) ≠ 1 := g.elim (bb cl ho.1 h) (bc cl ho.1 h)
  have cop : Nat.gcd u 5 = 1 := by
    rw [Nat.gcd_comm]
    exact Atom.coprime ⟨leaf5.ordinary.1,leaf5.2⟩ ho.2
  rwa [Nat.gcd_mul_right_right_of_gcd_eq_one cop] at ne

theorem row_point (cl : Clean s) {c' : Int} (h : CellUse s b r c 3 u)
    (g : CellUse s b r c' 15 v ∨ CellUse s b r c' 30 v) :
    ∃ p, Leaf p ∧ p ∣ u ∧ p ∣ v := by
  apply (support_meet h.1.1).mp
  have h3 : Slot s b r 3 u := ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  apply row_meets cl h3 h.1
  rcases g with g|g
  · left
    unfold Slot
    rw [show 3*(5*v) = 15*v by omega]
    exact ⟨g.2.2.1,fun _ => by omega,fun _ => g.2.2.2.2.1 (by decide)⟩
  right
  unfold Slot
  rw [show 6*(5*v) = 30*v by omega]
  exact ⟨g.2.2.1,fun _ => g.2.2.2.1 (by decide),fun _ => g.2.2.2.2.1 (by decide)⟩

theorem row_self (cl : Clean s) {c' : Int} (h : CellUse s b r c 3 u)
    (g : CellUse s b r c' 3 v) : ∃ p, Leaf p ∧ p ∣ u ∧ p ∣ v :=
  (support_meet h.1.1).mp (bb (s := s) (b := b) (r := r) cl h.1.1
    ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩ ⟨g.2.2.1,g.2.2.2.1,g.2.2.2.2.1⟩)

theorem row_excluded (cl : Clean s) (h : CellUse s b r c 3 u)
    (g : Slot s b r 3 5 ∨ Slot s b r 6 5) : False :=
  row_meets (v := 1) (b := b) (r := r) cl ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩ h.1 g
    (Nat.gcd_one_right _)

theorem core_rows (core : SixCore s b) (diff : s.a 15 % 3 ≠ s.a 30 % 3)
    (hr : Row s r) : s.a 15 % 3 = r % 3 ∨ s.a 30 % 3 = r % 3 := by
  have h := hr core.2.1
  have avail : r % 3 = (s.a 3+1) % 3 ∨ r % 3 = (s.a 3+2) % 3 := by omega
  have h15 := core.2.2.2.2.1.2.2.1
  have h30 := core.2.2.2.2.2.1.2.2.1
  grind

theorem split_no_row (cl : Clean s) (core : SixCore s b)
    (diff : s.a 15 % 3 ≠ s.a 30 % 3) (hr : Row s r) : ¬CellUse s b r c 3 u := by
  intro h
  apply row_excluded cl h
  have h15 := core.2.2.2.2.1
  have h30 := core.2.2.2.2.2.1
  rcases core_rows core diff hr with e|e
  · exact .inl ⟨h15.1,fun _ => by omega,fun _ => e⟩
  exact .inr ⟨h30.1,fun _ => h30.2.1 (by decide),fun _ => e⟩

theorem together_long (cl : Clean s) (core : SixCore s b)
    (same : s.a 15 % 3 = s.a 30 % 3) (h : CellUse s b r c 3 u) :
    s.a 15 % 3 ≠ r % 3 ∧ s.a 30 % 3 ≠ r % 3 := by
  have ne : s.a 15 % 3 ≠ r % 3 := fun e =>
    row_excluded cl h (.inl ⟨core.2.2.2.2.1.1,fun _ => by omega,fun _ => e⟩)
  exact ⟨ne,by rw [←same]; exact ne⟩

end NDCSGeneral.Q3
