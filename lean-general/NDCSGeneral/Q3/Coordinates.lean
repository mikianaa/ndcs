import NDCSGeneral.Q3.Leaves
import NDCSGeneral.Q3.Distortion

namespace NDCSGeneral.Q3
open Classical

def Atom (p : Nat) := 1 < p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

variable {p q n m : Nat}

theorem atom_factor (hn : 1 < n) : ∃ p, Atom p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Atom n
    · exact ⟨n,h,Nat.dvd_refl n⟩
    apply Classical.byContradiction
    intro none
    apply h
    refine ⟨hn,?_⟩
    intro k hk
    have le := Nat.le_of_dvd (by omega : 0 < n) hk
    have pos : 0 < k := Nat.pos_of_dvd_of_pos hk (by omega)
    by_cases small : 1 < k ∧ k < n
    · obtain ⟨p,hp,hpk⟩ := ih k small.2 small.1
      exact False.elim (none ⟨p,hp,Nat.dvd_trans hpk hk⟩)
    omega

theorem Atom.coprime (hp : Atom p) (h : ¬p ∣ n) : Nat.gcd p n = 1 :=
  (hp.2 _ (Nat.gcd_dvd_left p n)).resolve_right (fun e => h (Nat.gcd_eq_left_iff_dvd.mp e))

theorem Atom.leaf (hp : Atom p) (hn : Ordinary n) (hd : p ∣ n) : Leaf p := by
  have h := hp.1
  have ne2 : p ≠ 2 := by rintro rfl; exact hn.2.2.1 hd
  have ne3 : p ≠ 3 := by rintro rfl; exact hn.2.2.2 hd
  have ne4 : p ≠ 4 := by rintro rfl; exact hn.2.2.1 (Nat.dvd_trans (by decide) hd)
  exact ⟨by omega,hp.2⟩

theorem support_dvd (hs : Sqfree n) (h : ∀ p, Atom p → p ∣ n → p ∣ m) : n ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have nz : n ≠ 0 := by rintro rfl; exact absurd (hs 2 (Nat.dvd_zero _)) (by decide)
    by_cases hn : n = 1
    · rw [hn]; exact Nat.one_dvd _
    obtain ⟨p,hp,k,rfl⟩ := atom_factor (by omega : 1 < n)
    have hd := Nat.dvd_mul_right p k
    have he := Nat.dvd_mul_left k p
    have g : Nat.gcd k p = 1 := by
      rw [Nat.gcd_comm]
      exact hp.coprime (fun e => Nat.ne_of_gt hp.1 (hs p (Nat.mul_dvd_mul_left p e)))
    have lt : k < p*k := by
      have pos := Nat.pos_of_dvd_of_pos he (by omega)
      simpa using Nat.mul_lt_mul_of_pos_right hp.1 pos
    have hk := ih k lt (fun a ha => hs a (Nat.dvd_trans ha he))
      (fun q hq hqk => h q hq (Nat.dvd_trans hqk he))
    obtain ⟨v,rfl⟩ := h p hp hd
    have hg := Nat.gcd_eq_left hk
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one g] at hg
    exact Nat.mul_dvd_mul_left p (Nat.gcd_eq_left_iff_dvd.mp hg)

theorem support_unique (hn : Ordinary n) (hm : Ordinary m)
    (h : ∀ p, Leaf p → (p ∣ n ↔ p ∣ m)) : n = m :=
  Nat.dvd_antisymm
    (support_dvd hn.2.1 fun p hp hd => (h p (hp.leaf hn hd)).mp hd)
    (support_dvd hm.2.1 fun p hp hd => (h p (hp.leaf hm hd)).mpr hd)

theorem support_meet (hn : Ordinary n) :
    Nat.gcd n m ≠ 1 ↔ ∃ p, Leaf p ∧ p ∣ n ∧ p ∣ m := by
  constructor
  · intro h
    have := Nat.gcd_pos_of_pos_left m (Nat.lt_trans Nat.zero_lt_one hn.1)
    obtain ⟨p,hp,hd⟩ := atom_factor (by omega : 1 < Nat.gcd n m)
    have hd' := Nat.dvd_trans hd (Nat.gcd_dvd_left n m)
    exact ⟨p,hp.leaf hn hd',hd',Nat.dvd_trans hd (Nat.gcd_dvd_right n m)⟩
  rintro ⟨p,hp,hd,he⟩ h
  have := Nat.dvd_gcd hd he
  rw [h] at this
  exact Nat.ne_of_gt hp.ordinary.1 (Nat.eq_one_of_dvd_one this)

theorem tuple_iff (hn : Ordinary n) (a x : Int) :
    InClass a n x ↔ ∀ p, Leaf p → p ∣ n → InClass a p x := by
  refine ⟨fun h _ _ hd => restrict hd h,?_⟩
  intro h
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  apply Int.natAbs_dvd_natAbs.mp
  apply support_dvd hn.2.1
  intro p hp hd
  exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h p (hp.leaf hn hd) hd)))

/-- Simultaneous lift of arbitrary prime digits. -/
theorem grid_lift (qs : List Nat) (nd : qs.Nodup) (pr : ∀ p ∈ qs, Atom p)
    (x : Nat → Nat) : ∃ y : Int, ∀ p ∈ qs, InClass (x p) p y := by
  suffices ∃ M : Nat, (∀ p ∈ qs, p ∣ M) ∧ (∀ p, Atom p → p ∉ qs → Nat.gcd p M = 1) ∧
      ∃ y : Int, ∀ p ∈ qs, InClass (x p) p y from this.choose_spec.2.2
  induction qs with
  | nil => exact ⟨1,by simp,by simp,0,by simp⟩
  | cons p qs ih =>
    obtain ⟨np,nq⟩ := List.nodup_cons.mp nd
    obtain ⟨M,d,c,y,hy⟩ := ih nq (fun q h => pr q (List.mem_cons_of_mem _ h))
    have hp := pr p (by simp)
    obtain ⟨z,hz,hzy⟩ := (classes_meet_iff (x p) y p M).mpr (by simp [c p hp np])
    refine ⟨p*M,?_,?_,z,?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.dvd_mul_right ..
      exact Nat.dvd_trans (d _ h) (Nat.dvd_mul_left ..)
    · intro q hq h
      simp only [List.mem_cons,not_or] at h
      have g := hq.coprime (n := p) (fun hd =>
        h.1 ((hp.2 q hd).resolve_left (Nat.ne_of_gt hq.1)))
      rw [Nat.gcd_mul_right_right_of_gcd_eq_one g,c _ hq h.2]
    intro q h
    rcases List.mem_cons.mp h with rfl|h
    · exact hz
    exact Eq.trans (restrict (d _ h) hzy) (hy _ h)

noncomputable def primes (lo N : Nat) := (List.range (N+1)).filter
  (fun p => decide (lo ≤ p ∧ Atom p))

theorem primes_mem {lo N : Nat} : p ∈ primes lo N ↔ p ≤ N ∧ lo ≤ p ∧ Atom p := by
  simp [primes,Nat.lt_succ_iff]

theorem primes_nodup (lo N : Nat) : (primes lo N).Nodup :=
  List.filter_sublist.nodup List.nodup_range

def residue (a : Int) (p : Nat) := (a % p).toNat

theorem project_grid {α : Type} {L : List α} {F : α → Prop} {d : α → Nat} {a : α → Int}
    {lo N : Nat}
    (cov : ∀ y : Int, ∃ i ∈ L, F i ∧ InClass (a i) (d i) y)
    (ht : ∀ i ∈ L, F i → ∃ p ∈ primes lo N, p ∣ d i) :
    Sieve.grid L (fun i p => p ∣ d i) (fun i => residue (a i)) (primes lo N) F := by
  intro x
  obtain ⟨y,hy⟩ := grid_lift _ (primes_nodup lo N) (fun _ h => (primes_mem.mp h).2.2) x
  obtain ⟨i,hi,hf,hx⟩ := cov y
  refine ⟨i,hi,hf,ht i hi hf,?_⟩
  intro p hp hd
  have eq := Eq.trans (Eq.symm (restrict hd hx)) (hy p hp)
  change (a i % p).toNat = _
  rw [eq,← Int.natCast_emod,Int.toNat_natCast]


/-- A fixed set of possible tags at every modulus, including unused slots. -/
def entries (tags : List Nat) (N : Nat) : List (Nat × Nat) :=
  tags.flatMap (fun k => (List.range (N+1)).map (Prod.mk k))

theorem entries_mem {tags : List Nat} {N k n : Nat} :
    (k,n) ∈ entries tags N ↔ k ∈ tags ∧ n ≤ N := by
  simp [entries,Nat.lt_succ_iff]

theorem entries_nodup {tags : List Nat} (nd : tags.Nodup) (N : Nat) :
    (entries tags N).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    exact List.Pairwise.map (Prod.mk k) (fun _ _ ne h => ne (congrArg Prod.snd h)) List.nodup_range
  apply List.Pairwise.imp _ nd
  intro a b ne x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq)

def requires (i : Nat × Nat) (p : Nat) := p ∣ i.2

noncomputable def charge (tags : List Nat) (N : Nat) (t : Nat → Nat)
    (use : Nat → Nat → Prop) :=
  Sieve.price (entries tags N) requires t (primes 5 N) (fun i => use i.1 i.2)

theorem charge_lower {tags : List Nat} {N : Nat} {t : Nat → Nat}
    {use : Nat → Nat → Prop} (a : Nat → Nat → Int)
    (ht : Sieve.valid t (primes 5 N))
    (ho : ∀ k n, use k n → Ordinary n)
    (cov : ∀ y : Int, ∃ k n, k ∈ tags ∧ n ≤ N ∧ use k n ∧ InClass (a k n) n y) :
    Sieve.den t (primes 5 N) ≤ charge tags N t use := by
  apply Sieve.cover_price _ _ _ (fun i => residue (a i.1 i.2)) (primes_nodup 5 N) ht
  apply project_grid (d := Prod.snd) (a := fun i => a i.1 i.2)
  · intro y
    obtain ⟨k,n,hk,hn,hu,hx⟩ := cov y
    exact ⟨(k,n),entries_mem.mpr ⟨hk,hn⟩,hu,hx⟩
  rintro ⟨k,n⟩ hi hu
  have hn := ho k n hu
  obtain ⟨p,hp,hd⟩ := atom_factor hn.1
  have hle := Nat.le_trans (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hn.1) hd)
    (entries_mem.mp hi).2
  exact ⟨p,primes_mem.mpr ⟨hle,(hp.leaf hn hd).1,hp⟩,hd⟩

end NDCSGeneral.Q3
