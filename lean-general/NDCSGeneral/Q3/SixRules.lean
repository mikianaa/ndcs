import NDCSGeneral.Q3.ForwardStar

namespace NDCSGeneral.Q3.Forward
open Three

abbrev ListAt := Nat → Prop
def Meet (U : ListAt) := ∀ n m, U n → U m → Nat.gcd n m ≠ 1
def NoOne (U : ListAt) := ∀ p, Leaf p → ¬U p
def lifted (U : ListAt) : Slots := fun _ n => U n
def ThreeSet (n : Nat) := ∃ p a b, Leaf p ∧ Leaf a ∧ Leaf b ∧ p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ n=p*a*b

/-- The rank restrictions are expressed by forbidding the shorter products.
For application the family is a list of ordinary squarefree supports. -/
inductive Rule (U : ListAt) : Prop where
  | rank4 (noPair : ∀ n, ¬edge (lifted U) n) (noTriple : ∀ n, U n → ¬ThreeSet n)
  | triple (p a b : Nat) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
      (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
      (noPair : ∀ n, ¬edge (lifted U) n) (used : U (p*a*b))
      (all : ∀ n, U n → p ∣ n ∨ a ∣ n ∨ b ∣ n)
  | pair (p a : Nat) (hp : Leaf p) (ha : Leaf a) (pa : p ≠ a) (used : U (p*a))
      (only : ∀ n, edge (lifted U) n → n = p*a)
      (all : ∀ n, U n → p ∣ n ∨ a ∣ n)
  | fork (p a b : Nat) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
      (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
      (ua : U (p*a)) (ub : U (p*b))
      (only : ∀ n, edge (lifted U) n → n = p*a ∨ n = p*b)
      (all : ∀ n, U n → p ∣ n ∨ a ∣ n ∧ b ∣ n)
  | triangle (p a b : Nat) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
      (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
      (ua : U (p*a)) (ub : U (p*b)) (uc : U (a*b))
      (all : ∀ n, U n → (p ∣ n ∧ a ∣ n) ∨ (p ∣ n ∧ b ∣ n) ∨ (a ∣ n ∧ b ∣ n))
  | star (arms : Three.star (lifted U))

variable {U : ListAt}

theorem as_three (h : Meet U) : cross (lifted U) := by
  intro n m x y
  rcases y with a|a|a <;> exact h n m x.1 a.1

theorem arms {p a b : Nat} (h : Meet U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b) (ua : U (p*a)) (ub : U (p*b)) : Rule U := by
  have f {x y n} (i : Leaf x) (j : Leaf y) (k : U (x*y)) (m : U n) : x ∣ n ∨ y ∣ n :=
    edge_forces (as_three h) i j ⟨k,k,k⟩ (.inl ⟨m,m⟩)
  by_cases u : U (a*b)
  · refine .triangle p a b hp ha hb pa pb ab ua ub u ?_
    intro n m
    have := f hp ha ua m
    have := f hp hb ub m
    have := f ha hb u m
    grind
  have g (n : Nat) (m : U n) : p ∣ n ∨ a ∣ n ∧ b ∣ n := by
    have := f hp ha ua m
    have := f hp hb ub m
    grind
  by_cases t : ∃ n, edge (lifted U) n ∧ n ≠ p*a ∧ n ≠ p*b
  · obtain ⟨n,e,x,y⟩ := t
    have d : p ∣ n := by
      rcases g n e.1.1 with d|⟨i,j⟩
      · exact d
      obtain ⟨c,hc,_,rfl⟩ := orient ha e i
      have eq := (leaf_mul hb ha hc j).resolve_left (Ne.symm ab)
      subst c
      exact (u e.1.1).elim
    obtain ⟨c,hc,pc,rfl⟩ := orient hp e d
    refine .star ⟨p,a,b,c,hp,ha,hb,hc,pa,pb,pc,ab,by rintro rfl; contradiction,
      by rintro rfl; contradiction,⟨ua,ua,ua⟩,⟨ub,ub,ub⟩,e.1,?_⟩
    intro k m
    have mk : U k := by rcases m with j|j|j <;> exact j.1
    have := g k mk
    have := f hp hc e.1.1 mk
    grind
  exact .fork p a b hp ha hb pa pb ab ua ub (by intro n e; grind) g

theorem classify (h : Meet U) : Rule U := by
  by_cases t : ∃ n, edge (lifted U) n
  · obtain ⟨_,⟨x,p,a,hp,ha,pa,rfl⟩⟩ := t
    have hit (n : Nat) (m : U n) := edge_forces (as_three h) hp ha x
      (m := n) (.inl ⟨m,m⟩)
    by_cases k : ∃ n, edge (lifted U) n ∧ n ≠ p*a
    · obtain ⟨n,e,ne⟩ := k
      rcases hit n e.1.1 with d|d
      · obtain ⟨b,hb,pb,rfl⟩ := orient hp e d
        exact arms h hp ha hb pa pb (by rintro rfl; contradiction) x.1 e.1.1
      obtain ⟨b,hb,ab,rfl⟩ := orient ha e d
      rw [Nat.mul_comm p a] at x ne
      exact arms h ha hp hb pa.symm ab (by rintro rfl; contradiction) x.1 e.1.1
    exact .pair p a hp ha pa x.1 (by intro n e; grind) hit
  have no (n : Nat) (m : edge (lifted U) n) := t ⟨n,m⟩
  by_cases y : ∃ n, U n ∧ ThreeSet n
  · obtain ⟨_,m,p,a,b,hp,ha,hb,pa,pb,ab,rfl⟩ := y
    refine .triple p a b hp ha hb pa pb ab no m ?_
    intro n k
    by_cases d : p ∣ n
    · exact .inl d
    by_cases e : a ∣ n
    · exact .inr (.inl e)
    have g := h _ _ m k
    rw [Nat.mul_assoc,Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨hp.ordinary.1,hp.2⟩ d),
      Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨ha.ordinary.1,ha.2⟩ e)] at g
    exact .inr (.inr (hb.dvd_of_gcd g))
  exact .rank4 no (fun n m g => y ⟨n,m,g⟩)

def Classified (U : ListAt) :=
  (∃ p, Leaf p ∧ U p ∧ ∀ n, U n → p ∣ n) ∨ (NoOne U ∧ Rule U)

theorem alternatives (h : Meet U) : Classified U := by
  by_cases x : ∃ p, Leaf p ∧ U p
  · obtain ⟨p,i,j⟩ := x
    exact .inl ⟨p,i,j,fun n m => i.dvd_of_gcd (h _ _ j m)⟩
  exact .inr ⟨fun p i j => x ⟨p,i,j⟩,classify h⟩

end NDCSGeneral.Q3.Forward
