import NDCSGeneral.Q3.Coordinates

/-! A product-box interface for Q(3), using only prime lower bounds on the
coordinate alphabet sizes. Neither direction assumes algebra on the alphabets. -/
namespace NDCSGeneral.Q3.ProductBox
open Classical

private def product : List Nat → Nat
  | [] => 1
  | p::S => p * product S

private theorem atom_dvd_mul {p a b : Nat} (hp : Atom p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  right
  have hg := Nat.gcd_eq_left h
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one (hp.coprime ha)] at hg
  exact Nat.gcd_eq_left_iff_dvd.mp hg

private theorem atom_mem_prod {p : Nat} (hp : Atom p) {S : List Nat}
    (hS : ∀ q ∈ S, Atom q) : p ∣ product S ↔ p ∈ S := by
  induction S with
  | nil =>
    simp only [product,List.not_mem_nil,iff_false]
    exact fun h => Nat.ne_of_gt hp.1 (Nat.eq_one_of_dvd_one h)
  | cons q S ih =>
    have ht : ∀ r ∈ S, Atom r := fun r hr => hS r (List.mem_cons_of_mem _ hr)
    rw [product,List.mem_cons]
    constructor
    · intro h
      rcases atom_dvd_mul hp h with hq | hs
      · exact .inl (((hS q (by simp)).2 p hq).resolve_left (Nat.ne_of_gt hp.1))
      · exact .inr ((ih ht).mp hs)
    · rintro (rfl | h)
      · exact Nat.dvd_mul_right ..
      exact Nat.dvd_trans ((ih ht).mpr h) (Nat.dvd_mul_left ..)

private theorem prod_pos {S : List Nat} (hS : ∀ q ∈ S, Atom q) : 0 < product S := by
  induction S with
  | nil => decide
  | cons q S ih =>
    rw [product]
    exact Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one (hS q (by simp)).1)
      (ih (fun r hr => hS r (List.mem_cons_of_mem _ hr)))

private theorem prod_squarefree {S : List Nat} (nd : S.Nodup)
    (hS : ∀ p ∈ S, Atom p) : Sqfree (product S) := by
  induction S with
  | nil =>
    intro k hk
    simp only [product] at hk
    exact Nat.eq_one_of_dvd_one (Nat.dvd_trans (Nat.dvd_mul_right k k) hk)
  | cons q S ih =>
    obtain ⟨nq,ns⟩ := List.nodup_cons.mp nd
    have hq := hS q (by simp)
    have ht : ∀ p ∈ S, Atom p := fun p hp => hS p (List.mem_cons_of_mem _ hp)
    have sf := ih ns ht
    intro k hk
    apply Classical.byContradiction
    intro hn
    have kp : 0 < k := by
      apply Classical.byContradiction
      intro h
      have hz : k = 0 := by omega
      subst k
      have pos := prod_pos hS
      simp at hk
      omega
    obtain ⟨p,hp,hpk⟩ := atom_factor (by omega : 1 < k)
    have hpp := Nat.dvd_trans (Nat.mul_dvd_mul hpk hpk) hk
    simp only [product] at hpp
    have hpq := Nat.dvd_trans (Nat.dvd_mul_right p p) hpp
    by_cases eq : p = q
    · subst p
      have hqd := Nat.dvd_of_mul_dvd_mul_left (Nat.lt_trans Nat.zero_lt_one hq.1) hpp
      exact nq ((atom_mem_prod hq ht).mp hqd)
    have hnot : ¬ p ∣ q := fun h => eq (((hq.2 p h).resolve_left (Nat.ne_of_gt hp.1)))
    have hpd := (atom_dvd_mul hp hpq).resolve_left hnot
    obtain ⟨r,hr⟩ := hpd
    have hpp' : p*p ∣ p*(q*r) := by rwa [hr,Nat.mul_left_comm q p r] at hpp
    have hd := Nat.dvd_of_mul_dvd_mul_left (Nat.lt_trans Nat.zero_lt_one hp.1) hpp'
    have hpr := (atom_dvd_mul hp hd).resolve_left hnot
    have hpps : p*p ∣ product S := by
      rw [hr]
      exact Nat.mul_dvd_mul_left p hpr
    exact Nat.ne_of_gt hp.1 (sf p hpps)

private theorem tuple_iff_all {S : List Nat} (nd : S.Nodup) (hS : ∀ p ∈ S, Atom p)
    (a x : Int) : InClass a (product S) x ↔ ∀ p ∈ S, InClass a p x := by
  constructor
  · intro h p hp
    exact restrict ((atom_mem_prod (hS p hp) hS).mpr hp) h
  intro h
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  apply Int.natAbs_dvd_natAbs.mp
  apply support_dvd (prod_squarefree nd hS)
  intro p hp hd
  exact Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (h p ((atom_mem_prod hp hS).mp hd))))

/-- Finite product of arbitrary alphabets indexed by distinct primes, each
containing at least p distinguishable values. At most one cylinder per
nonempty coordinate support. -/
structure System (X : Nat → Type) (qs : List Nat) (n : Nat) where
  coord_nodup : qs.Nodup
  coord_atom : ∀ p ∈ qs, Atom p
  embed : ∀ p, p ∈ qs → Fin p → X p
  embed_inj : ∀ p (hp : p ∈ qs) (u v : Fin p), embed p hp u = embed p hp v → u = v
  support : Fin n → List Nat
  support_nodup : ∀ i, (support i).Nodup
  support_nonempty : ∀ i, support i ≠ []
  support_subset : ∀ i p, p ∈ support i → p ∈ qs
  support_unique : ∀ i j, (∀ p, p ∈ support i ↔ p ∈ support j) → i = j
  fixed : ∀ i p, p ∈ support i → X p

def Point (X : Nat → Type) (qs : List Nat) := ∀ p, p ∈ qs → X p

def Contains {X : Nat → Type} {qs : List Nat} {n : Nat}
    (B : System X qs n) (i : Fin n) (x : Point X qs) : Prop :=
  ∀ p (hp : p ∈ B.support i), x p (B.support_subset i p hp) = B.fixed i p hp

def CoversBox {X : Nat → Type} {qs : List Nat} {n : Nat} (B : System X qs n) : Prop :=
  ∀ x : Point X qs, ∃ i, Contains B i x

def BoxHit {X : Nat → Type} {qs : List Nat} {n : Nat} (B : System X qs n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ g : Nat, (g=2 ∨ g=3) ∧
    (∀ p, (p ∈ B.support i ∧ p ∈ B.support j) ↔ p = g) ∧
    ∃ x : Point X qs, Contains B i x ∧ Contains B j x

variable {X : Nat → Type} {qs : List Nat} {n : Nat}

private def modulus (B : System X qs n) (i : Fin n) := product (B.support i)
private theorem support_atom (B : System X qs n) (i : Fin n) :
    ∀ p ∈ B.support i, Atom p := fun p hp => B.coord_atom p (B.support_subset i p hp)

private theorem modulus_gt (B : System X qs n) (i : Fin n) : 1 < modulus B i := by
  unfold modulus
  have hn := B.support_nonempty i
  have ha := support_atom B i
  cases h : B.support i with
  | nil => exact False.elim (hn h)
  | cons p S =>
    change 1 < p * product S
    have hp := (ha p (by simp [h])).1
    have pos := prod_pos (fun q hq => ha q (by rw [h]; exact List.mem_cons_of_mem _ hq))
    have le := Nat.le_mul_of_pos_right p pos
    omega

private theorem modulus_inj (B : System X qs n) {i j : Fin n}
    (h : modulus B i = modulus B j) : i = j := by
  apply B.support_unique
  intro p
  constructor
  · intro hp
    apply (atom_mem_prod (support_atom B i p hp) (support_atom B j)).mp
    change p ∣ modulus B j
    rw [←h]
    exact (atom_mem_prod (support_atom B i p hp) (support_atom B i)).mpr hp
  · intro hp
    apply (atom_mem_prod (support_atom B j p hp) (support_atom B i)).mp
    change p ∣ modulus B i
    rw [h]
    exact (atom_mem_prod (support_atom B j p hp) (support_atom B j)).mpr hp

private def digit (x : Int) (p : Nat) (h : 0 < p) : Fin p :=
  ⟨(x % (p : Int)).toNat, by
    have h0 := Int.emod_nonneg x (by omega : (p:Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by omega : 0 < (p:Int))
    omega⟩

private def pointOf (B : System X qs n) (x : Int) : Point X qs :=
  fun p hp => B.embed p hp (digit x p (Nat.lt_trans Nat.zero_lt_one (B.coord_atom p hp).1))

private theorem point_contains_iff (B : System X qs n) (i : Fin n) {a x : Int}
    (ha : Contains B i (pointOf B a)) :
    Contains B i (pointOf B x) ↔ InClass a (modulus B i) x := by
  rw [modulus,tuple_iff_all (B.support_nodup i) (support_atom B i)]
  constructor
  · intro hx p hp
    have heq := Eq.trans (hx p hp) (ha p hp).symm
    unfold pointOf at heq
    have h1 := B.embed_inj p (B.support_subset i p hp) _ _ heq
    have hv := congrArg Fin.val h1
    change (x % (p:Int)).toNat = (a % (p:Int)).toNat at hv
    have pp := (support_atom B i p hp).1
    have hx0 := Int.emod_nonneg x (by omega : (p:Int) ≠ 0)
    have ha0 := Int.emod_nonneg a (by omega : (p:Int) ≠ 0)
    unfold InClass
    omega
  · intro h p hp
    have he := h p hp
    unfold InClass at he
    have pp := Nat.lt_trans Nat.zero_lt_one (support_atom B i p hp).1
    have hh : digit x p pp = digit a p pp := Fin.ext (congrArg Int.toNat he)
    unfold pointOf at *
    rw [hh]
    exact ha p hp

private theorem list_bound (ds : List Nat) : ∃ N, ∀ d ∈ ds, d ≤ N := by
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨max d N,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact Nat.le_max_left ..
    exact Nat.le_trans (hN e he) (Nat.le_max_right ..)

/-- Restrict a cover to the embedded prime-sized grid and identify it with a
square-free residue-class cover. Inconsistent cylinders disappear. -/
theorem of_arithmetic (target : Target) (B : System X qs n) (cov : CoversBox B) : BoxHit B := by
  let mem : Nat → Prop := fun d => ∃ i : Fin n, modulus B i = d ∧ ∃ a : Int, Contains B i (pointOf B a)
  let res : Nat → Int := fun d => if h : mem d then h.choose_spec.2.choose else 0
  have res_spec : ∀ d, (h : mem d) → modulus B h.choose = d ∧ Contains B h.choose (pointOf B (res d)) := by
    intro d h
    refine ⟨h.choose_spec.1,?_⟩
    simpa [res,dif_pos h] using h.choose_spec.2.choose_spec
  obtain ⟨N,hN⟩ := list_bound (List.ofFn (modulus B))
  let F : Family := {
    mem := mem
    a := res
    finite := ⟨N,by
      intro d h
      obtain ⟨i,rfl,_⟩ := h
      exact hN _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
    gt := by
      intro d h
      obtain ⟨i,rfl,_⟩ := h
      exact modulus_gt B i
    sq := by
      intro d h
      obtain ⟨i,rfl,_⟩ := h
      exact prod_squarefree (B.support_nodup i) (support_atom B i)
  }
  have coverF : Covers F := by
    intro x
    obtain ⟨i,hi⟩ := cov (pointOf B x)
    have hd : mem (modulus B i) := ⟨i,rfl,x,hi⟩
    have hs := res_spec _ hd
    have he := modulus_inj B hs.1
    refine ⟨modulus B i,hd,?_⟩
    change InClass (res (modulus B i)) (modulus B i) x
    have hc : Contains B i (pointOf B (res (modulus B i))) := by simpa only [he] using hs.2
    exact (point_contains_iff B i hc).mp hi
  obtain ⟨x,hx⟩ := target F coverF
  have hit : ∃ g, (g=2 ∨ g=3) ∧ Hit F g x :=
    hx.elim (fun h => ⟨2,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  obtain ⟨g,hg,d,e,hd,he,hne,hgcd,hxd,hxe⟩ := hit
  have hs := res_spec d hd
  have ht := res_spec e he
  let i := hd.choose
  let j := he.choose
  change modulus B i = d ∧ Contains B i (pointOf B (res d)) at hs
  change modulus B j = e ∧ Contains B j (pointOf B (res e)) at ht
  refine ⟨i,j,?_,g,hg,?_,pointOf B x,?_,?_⟩
  · intro h
    exact hne (hs.1.symm.trans (h ▸ ht.1))
  · intro p
    constructor
    · rintro ⟨hpi,hpj⟩
      have hp := support_atom B i p hpi
      have h1 : p ∣ d := hs.1 ▸ (atom_mem_prod hp (support_atom B i)).mpr hpi
      have h2 : p ∣ e := ht.1 ▸ (atom_mem_prod hp (support_atom B j)).mpr hpj
      have hg' := Nat.dvd_gcd h1 h2
      rw [hgcd] at hg'
      have hgt := hp.1
      rcases hg with rfl|rfl
      · have := Nat.le_of_dvd (by decide : 0<2) hg'
        omega
      · have hpne : p ≠ 2 := by intro h; subst p; contradiction
        have := Nat.le_of_dvd (by decide : 0<3) hg'
        omega
    · intro hp
      subst p
      have ha : Atom g := by
        refine ⟨by rcases hg with rfl|rfl <;> decide,?_⟩
        intro k hk
        rcases hg with rfl|rfl
        · have := Nat.le_of_dvd (by decide : 0<2) hk
          have := Nat.pos_of_dvd_of_pos hk (by decide : 0<2)
          omega
        · have := Nat.le_of_dvd (by decide : 0<3) hk
          have := Nat.pos_of_dvd_of_pos hk (by decide : 0<3)
          have hkne : k ≠ 2 := by intro h; subst k; exact (by decide : ¬2∣3) hk
          omega
      have hgd : g ∣ d := by rw [←hgcd]; exact Nat.gcd_dvd_left d e
      have hge : g ∣ e := by rw [←hgcd]; exact Nat.gcd_dvd_right d e
      have hgi : g ∣ modulus B i := by rw [hs.1]; exact hgd
      have hgj : g ∣ modulus B j := by rw [ht.1]; exact hge
      exact ⟨(atom_mem_prod ha (support_atom B i)).mp hgi,
        (atom_mem_prod ha (support_atom B j)).mp hgj⟩
  · apply (point_contains_iff B i hs.2).mpr
    exact hs.1.symm ▸ hxd
  · apply (point_contains_iff B j ht.2).mpr
    exact ht.1.symm ▸ hxe

/-- Recover the square-free residue-class statement from the prime-sized
product boxes by the Chinese remainder theorem. -/
theorem arithmetic_of_box
    (box : ∀ {qs : List Nat} {n : Nat}, (B : System Fin qs n) → CoversBox B → BoxHit B)
    {n : Nat} (d : Fin n → Nat) (a : Fin n → Int)
    (distinct : ∀ i j, d i = d j → i = j)
    (gt : ∀ i, 1 < d i) (sq : ∀ i, Sqfree (d i))
    (cov : ∀ x : Int, ∃ i, InClass (a i) (d i) x) :
    ∃ i j, i ≠ j ∧ d i ≠ d j ∧ (Nat.gcd (d i) (d j) = 2 ∨ Nat.gcd (d i) (d j) = 3) ∧
      ∃ x : Int, InClass (a i) (d i) x ∧ InClass (a j) (d j) x := by
  obtain ⟨N,hN⟩ := list_bound (List.ofFn d)
  have bound : ∀ i, d i ≤ N := fun i => hN _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let Q := primes 2 N
  let S : Fin n → List Nat := fun i => Q.filter (fun p => decide (p ∣ d i))
  have hs : ∀ i p, p ∈ S i ↔ Atom p ∧ p ∣ d i := by
    intro i p
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := List.mem_filter.mp h
      exact ⟨(primes_mem.mp h1).2.2,of_decide_eq_true h2⟩
    · rintro ⟨hp,hd⟩
      apply List.mem_filter.mpr
      exact ⟨primes_mem.mpr ⟨Nat.le_trans (Nat.le_of_dvd (by have := gt i; omega) hd) (bound i),
        hp.1,hp⟩,decide_eq_true hd⟩
  let B : System Fin Q n := {
    coord_nodup := primes_nodup 2 N
    coord_atom := fun p h => (primes_mem.mp h).2.2
    embed := fun _ _ v => v
    embed_inj := fun _ _ _ _ h => h
    support := S
    support_nodup := fun i => List.filter_sublist.nodup (primes_nodup 2 N)
    support_nonempty := by
      intro i h
      obtain ⟨p,hp,hd⟩ := atom_factor (gt i)
      have hm := (hs i p).mpr ⟨hp,hd⟩
      rw [h] at hm
      exact List.not_mem_nil hm
    support_subset := fun i p h => (List.mem_filter.mp h).1
    support_unique := by
      intro i j h
      apply distinct
      apply Nat.dvd_antisymm
      · apply support_dvd (sq i)
        intro p hp hd
        exact ((hs j p).mp ((h p).mp ((hs i p).mpr ⟨hp,hd⟩))).2
      · apply support_dvd (sq j)
        intro p hp hd
        exact ((hs i p).mp ((h p).mpr ((hs j p).mpr ⟨hp,hd⟩))).2
    fixed := fun i p h => digit (a i) p (Nat.lt_trans Nat.zero_lt_one ((hs i p).mp h).1.1)
  }
  have covB : CoversBox B := by
    intro x
    let vals : Nat → Nat := fun p => if h : p ∈ Q then (x p h).val else 0
    obtain ⟨y,hy⟩ := grid_lift Q (primes_nodup 2 N) (fun _ h => (primes_mem.mp h).2.2) vals
    obtain ⟨i,hi⟩ := cov y
    refine ⟨i,?_⟩
    intro p hp
    have hq := B.support_subset i p hp
    have ep := restrict ((hs i p).mp hp).2 hi
    have eq := Eq.trans ep.symm (hy p hq)
    apply Fin.ext
    change (x p hq).val = ((a i) % (p:Int)).toNat
    have hv : vals p = (x p hq).val := dif_pos hq
    unfold InClass at eq
    rw [hv] at eq
    rw [←Int.natCast_emod] at eq
    have hx := (x p hq).isLt
    rw [Nat.mod_eq_of_lt hx] at eq
    exact (congrArg Int.toNat eq).symm
  obtain ⟨i,j,hij,g,hg,hmeet,x,hxi,hxj⟩ := box B covB
  have hm := (hmeet g).mpr rfl
  have hgd := ((hs i g).mp hm.1).2
  have hge := ((hs j g).mp hm.2).2
  have gcd_eq : Nat.gcd (d i) (d j) = g := by
    apply Nat.dvd_antisymm
    · apply support_dvd (fun k hk => sq i k (Nat.dvd_trans hk (Nat.gcd_dvd_left ..)))
      intro p hp hd
      have hpi := (hs i p).mpr ⟨hp,Nat.dvd_trans hd (Nat.gcd_dvd_left ..)⟩
      have hpj := (hs j p).mpr ⟨hp,Nat.dvd_trans hd (Nat.gcd_dvd_right ..)⟩
      have hpg := (hmeet p).mp ⟨hpi,hpj⟩
      exact hpg ▸ Nat.dvd_refl p
    exact Nat.dvd_gcd hgd hge
  refine ⟨i,j,hij,(fun h => hij (distinct i j h)),by rw [gcd_eq]; exact hg,?_⟩
  apply (classes_meet_iff (a i) (a j) (d i) (d j)).mpr
  rw [gcd_eq]
  have eq := Eq.trans (hxi g hm.1).symm (hxj g hm.2)
  have hv := congrArg Fin.val eq
  change ((a i) % (g:Int)).toNat = ((a j) % (g:Int)).toNat at hv
  have gp : 0 < g := by rcases hg with rfl|rfl <;> decide
  have hi0 := Int.emod_nonneg (a i) (by omega : (g:Int) ≠ 0)
  have hj0 := Int.emod_nonneg (a j) (by omega : (g:Int) ≠ 0)
  omega

#print axioms of_arithmetic
#print axioms arithmetic_of_box
end NDCSGeneral.Q3.ProductBox
