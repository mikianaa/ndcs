import NDCSGeneral.Q3.Coordinates

namespace NDCSGeneral.Q3.Three

abbrev Slots := Nat → Nat → Prop

def triple (U : Slots) (n : Nat) := U 1 n ∧ U 3 n ∧ U 6 n
def repeated (U : Slots) (n : Nat) :=
  (U 1 n ∧ U 3 n) ∨ (U 1 n ∧ U 6 n) ∨ (U 3 n ∧ U 6 n)

def cross (U : Slots) := ∀ n m, triple U n → repeated U m → Nat.gcd n m ≠ 1

def edge (U : Slots) (n : Nat) := triple U n ∧ ∃ p q, Leaf p ∧ Leaf q ∧ p ≠ q ∧ n = p*q

def few (U : Slots) := ∃ a b c, ∀ n, edge U n → n = a ∨ n = b ∨ n = c

def star (U : Slots) := ∃ p a b c, Leaf p ∧ Leaf a ∧ Leaf b ∧ Leaf c ∧
  p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  triple U (p*a) ∧ triple U (p*b) ∧ triple U (p*c) ∧
  ∀ n, repeated U n → p ∣ n ∨ (a ∣ n ∧ b ∣ n ∧ c ∣ n)

variable {U : Slots} {p a b c n m : Nat}

theorem triple.repeat (h : triple U n) : repeated U n := .inl ⟨h.1,h.2.1⟩

theorem leaf_eq (hp : Leaf p) (ha : Leaf a) (hd : p ∣ a) : p = a :=
  (ha.2 p hd).resolve_left (Nat.ne_of_gt hp.ordinary.1)

theorem leaf_mul (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (hd : p ∣ a*b) :
    p = a ∨ p = b := by
  by_cases h : p ∣ a
  · exact .inl (leaf_eq hp ha h)
  have g := Nat.gcd_eq_left hd
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one (Atom.coprime ⟨hp.ordinary.1,hp.2⟩ h)] at g
  exact .inr (leaf_eq hp hb (Nat.gcd_eq_left_iff_dvd.mp g))

theorem edge_forces (hx : cross U) (hp : Leaf p) (ha : Leaf a)
    (he : triple U (p*a)) (hr : repeated U m) : p ∣ m ∨ a ∣ m := by
  by_cases h : p ∣ m
  · exact .inl h
  have g := hx _ _ he hr
  rw [Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨hp.ordinary.1,hp.2⟩ h)] at g
  exact .inr (ha.dvd_of_gcd g)

theorem orient (hp : Leaf p) (he : edge U n) (hd : p ∣ n) :
    ∃ a, Leaf a ∧ p ≠ a ∧ n = p*a := by
  obtain ⟨_,a,b,ha,hb,hne,rfl⟩ := he
  rcases leaf_mul hp ha hb hd with rfl|rfl
  · exact ⟨_,hb,hne,rfl⟩
  exact ⟨_,ha,Ne.symm hne,Nat.mul_comm ..⟩

theorem fork (hx : cross U) (nf : ¬few U) :
    ∃ p a b, Leaf p ∧ Leaf a ∧ Leaf b ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧
      triple U (p*a) ∧ triple U (p*b) := by
  have outside (d e f : Nat) : ∃ n, edge U n ∧ n ≠ d ∧ n ≠ e ∧ n ≠ f := by
    apply Classical.byContradiction
    intro h
    exact nf ⟨d,e,f,by intro n hn; grind⟩
  obtain ⟨_,⟨h,p,a,hp,ha,hpa,rfl⟩,_⟩ := outside 0 0 0
  obtain ⟨m,hm,ne,_⟩ := outside (p*a) 0 0
  rcases edge_forces hx hp ha h hm.1.repeat with d|d
  · obtain ⟨b,hb,hpb,rfl⟩ := orient hp hm d
    exact ⟨p,a,b,hp,ha,hb,hpa,hpb,by rintro rfl; contradiction,h,hm.1⟩
  obtain ⟨b,hb,hab,rfl⟩ := orient ha hm d
  rw [Nat.mul_comm] at h ne
  exact ⟨a,p,b,ha,hp,hb,Ne.symm hpa,hab,by rintro rfl; contradiction,h,hm.1⟩

theorem few_or_star (hx : cross U) : few U ∨ star U := by
  by_cases nf : few U
  · exact .inl nf
  obtain ⟨p,a,b,hp,ha,hb,hpa,hpb,hab,h1,h2⟩ := fork hx nf
  have third : ∃ n, edge U n ∧ n ≠ p*a ∧ n ≠ p*b ∧ n ≠ a*b := by
    apply Classical.byContradiction
    intro h
    exact nf ⟨p*a,p*b,a*b,by intro n hn; grind⟩
  obtain ⟨n,hn,d,e,f⟩ := third
  have hd : p ∣ n := by
    apply Classical.byContradiction
    intro miss
    have da := (edge_forces hx hp ha h1 hn.1.repeat).resolve_left miss
    have db := (edge_forces hx hp hb h2 hn.1.repeat).resolve_left miss
    obtain ⟨c,hc,_,rfl⟩ := orient ha hn da
    have eq := (leaf_mul hb ha hc db).resolve_left (Ne.symm hab)
    exact f (congrArg (Nat.mul a) eq.symm)
  obtain ⟨c,hc,hpc,rfl⟩ := orient hp hn hd
  refine .inr ⟨p,a,b,c,hp,ha,hb,hc,hpa,hpb,hpc,hab,by rintro rfl; contradiction,
    by rintro rfl; contradiction,h1,h2,hn.1,?_⟩
  intro m hr
  by_cases h : p ∣ m
  · exact .inl h
  exact .inr ⟨(edge_forces hx hp ha h1 hr).resolve_left h,
    (edge_forces hx hp hb h2 hr).resolve_left h,
    (edge_forces hx hp hc hn.1 hr).resolve_left h⟩

/-- A structural alternative on the actual occupied slots. Counting a
coincident tuple twice is safe because only occupancy is required. -/
inductive Shape (U : Slots) : Prop where
  | centre (p : Nat) (hp : Leaf p) (ht : triple U p)
      (through : ∀ n, repeated U n → p ∣ n)
  | marked (p : Nat) (hp : Leaf p) (hr : repeated U p)
      (none : ∀ q, Leaf q → ¬triple U q)
      (compulsory : ∀ q n, Leaf q → repeated U q → triple U n → q ∣ n)
  | sparse (none : ∀ p, Leaf p → ¬repeated U p) (small : few U)
  | radial (none : ∀ p, Leaf p → ¬repeated U p) (arms : star U)

theorem classify (hx : cross U) : Shape U := by
  by_cases ht : ∃ p, Leaf p ∧ triple U p
  · obtain ⟨p,hp,ht⟩ := ht
    exact .centre p hp ht (fun n hr => hp.dvd_of_gcd (hx p n ht hr))
  by_cases hr : ∃ p, Leaf p ∧ repeated U p
  · obtain ⟨p,hp,hr⟩ := hr
    apply Shape.marked p hp hr (fun q hq h => ht ⟨q,hq,h⟩)
    intro q n hq hq' hn
    exact hq.dvd_of_gcd (by rw [Nat.gcd_comm]; exact hx _ _ hn hq')
  have noRep := fun p (hp : Leaf p) h => hr ⟨p,hp,h⟩
  exact (few_or_star hx).elim (.sparse noRep) (.radial noRep)

def restrictSlots (U : Slots) (N k n : Nat) :=
  (k = 1 ∨ k = 3 ∨ k = 6) ∧ n ≤ N ∧ Ordinary n ∧ U k n

/-- Necessary conditions on a counterexample, simultaneous for every
padded endpoint and valid schedule. No numerical input. -/
theorem obstruction (fail : ¬TripleRepeat) :
    ∃ (N : Nat) (U : Slots) (a : Nat → Nat → Int),
      (∀ k n, U k n → (k = 1 ∨ k = 3 ∨ k = 6) ∧ n ≤ N ∧ Ordinary n) ∧
      (∀ y : Int, ∃ k n, U k n ∧ InClass (a k n) n y) ∧ cross U ∧ Shape U ∧
      ∀ M, N ≤ M → ∀ τ, Sieve.valid τ (primes 5 M) →
        Sieve.den τ (primes 5 M) ≤ charge [1,3,6] M τ U := by
  apply Classical.byContradiction
  intro none
  apply fail
  intro N V a cov
  apply Classical.byContradiction
  intro no
  let W := restrictSlots V N
  have hx : cross W := by
    intro n m ht hr hg
    refine no ⟨n,m,ht.1.2.2.1,?_,hg,ht.1.2.2.2,ht.2.1.2.2.2,ht.2.2.2.2.2,?_⟩
    · rcases hr with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> exact h.2.2.1
    rcases hr with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
    · exact .inl ⟨h.2.2.2,g.2.2.2⟩
    · exact .inr (.inl ⟨h.2.2.2,g.2.2.2⟩)
    exact .inr (.inr ⟨h.2.2.2,g.2.2.2⟩)
  have cover (y : Int) : ∃ k n, W k n ∧ InClass (a k n) n y := by
    obtain ⟨k,n,hk,le,ho,hu,hy⟩ := cov y
    exact ⟨k,n,⟨hk,le,ho,hu⟩,hy⟩
  refine none ⟨N,W,a,fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩,cover,hx,classify hx,?_⟩
  intro M le τ hv
  apply charge_lower a hv (fun _ _ h => h.2.2.1)
  intro y
  obtain ⟨k,n,h,hy⟩ := cover y
  exact ⟨k,n,by simpa using h.1,Nat.le_trans h.2.1 le,h,hy⟩

end NDCSGeneral.Q3.Three
