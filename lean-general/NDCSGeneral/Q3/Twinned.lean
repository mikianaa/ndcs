import NDCSGeneral.Q3.TwoEdges
import NDCSGeneral.Q3.CrossEnd
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


theorem paired_twin (o : Solid D) (z : NoOne D) (s : Solid C) (v : NoOne C)
    (h : Linked D C) (hp : Leaf p) (ha : Leaf a) (pa : p ≠ a) (m : D (p*a))
    (u : Once D (p*a)) (x : PairHit D p a) : Twin D C := by
  have hit := linked_pair h hp ha m
  by_cases y : ∃ i j, edge (lifted C) i ∧ edge (lifted C) j ∧ i ≠ j
  · obtain ⟨_,_,i,j,n⟩ := y
    exact twin (restored o z u (two_edges (flip_link h) i j n)) (hit_price v hp ha hit)
      (by decide +kernel)
  have once : ∃ e, Once C e := by
    by_cases r : ∃ i, edge (lifted C) i
    · obtain ⟨i,t⟩ := r
      exact ⟨i,fun j q => Classical.byContradiction (fun n => y ⟨j,i,q,t,n⟩)⟩
    exact ⟨0,fun i t => (r ⟨i,t⟩).elim⟩
  obtain ⟨e,r⟩ := once
  have g := trim_three (U := C) hp ha ha (by intro i t; have := hit i t; grind)
  exact twin (fits_price (pair_fit o z hp ha pa u x) (cross_pair rfl rfl))
    (restored s v r g) (by decide +kernel)

theorem tripled_twin (o : Solid D) (z : NoOne D) (s : Solid C) (v : NoOne C)
    (h : Linked D C) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (m : D (p*a*b)) (np : ∀ n, ¬edge (lifted D) n) (cheap : Cheap D) : Twin D C := by
  have hit : Hits C p a b := by
    intro n k
    by_cases d : p ∣ n
    · exact .inl d
    by_cases e : a ∣ n
    · exact .inr (.inl e)
    have g := h _ _ m k
    rw [Nat.mul_assoc,Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨hp.ordinary.1,hp.2⟩ d),
      Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨ha.ordinary.1,ha.2⟩ e)] at g
    exact .inr (.inr (hb.dvd_of_gcd g))
  have t := trim_three hp ha hb hit
  by_cases y : ∃ i, edge (lifted C) i
  · obtain ⟨i,x⟩ := y
    by_cases r : Once C i
    · have g := restored s v r t
      obtain ⟨m,j,k,hj,hk,_,rfl⟩ := x
      have low : Trim D (779*10^33) := by
        refine ⟨_,_,?_,cross_shy (A := [j,k]) (B := []) rfl rfl⟩
        intro i L hi ps a l
        exact .inr (.inl ⟨l,hit_two ⟨hi,ps⟩ hj hk (linked_pair (flip_link h) hj hk m.1 _ a)⟩)
      exact twin (trimmed o z np low) g (by decide +kernel)
    have other : ∃ j, edge (lifted C) j ∧ j ≠ i := by
      exact Classical.byContradiction fun no => r (fun j a =>
        Classical.byContradiction fun ne => no ⟨j,a,ne⟩)
    obtain ⟨j,u,ne⟩ := other
    have cost : Priced (chargeU C) (1601*10^33) := by
      apply fits_price _ (cross_many (A := [p,a,b]) (B := []) rfl rfl)
      intro i L hi ps d
      exact .inl ⟨positive v hi d,hit_three ⟨hi,ps⟩ hp ha hb (hit _ d)⟩
    exact twin (trimmed o z np (two_edges (flip_link h) u x ne)) cost (by decide +kernel)
  exact twin cheap (trimmed s v (fun i x => y ⟨i,x⟩) t) (by decide +kernel)

theorem coupled (o : Solid D) (z : NoOne D) (s : Solid C) (v : NoOne C)
    (h : Linked D C) (m : Meet D)
    (high : (∀ n, ¬edge (lifted D) n) → (∀ n, D n → ¬ThreeSet n) →
      ∀ i, edge (lifted C) i → Twin D C) : Twin D C := by
  have cheap := intersecting o z m
  cases classify m with
  | rank4 np nt =>
    by_cases u : ∃ i, edge (lifted C) i
    · obtain ⟨i,e⟩ := u; exact high np nt i e
    have low : Trim C (1351*10^33) := by
      refine ⟨_,_,?_,cross_raw (A := []) (B := []) rfl rfl⟩
      intro i L hi ps t l
      exact .inr (.inl ⟨l,Nat.zero_le _⟩)
    exact twin (fits_price (high_fit o z np nt) (cross_high rfl rfl))
      (trimmed s v (fun i x => u ⟨i,x⟩) low) (by decide +kernel)
  | triple _ _ _ hp ha hb _ _ _ np d _ => exact tripled_twin o z s v h hp ha hb d np cheap
  | pair _ _ hp ha pa d u all => exact paired_twin o z s v h hp ha pa d u all
  | fork _ _ _ hp ha hb pa pb ab x y only all =>
    apply twin (fits_price (fork_fit o z hp ha hb pa pb ab only all) (cross_fork rfl rfl))
      (two_arms v hp ha hb ab _) (by decide +kernel)
    intro i t
    have := linked_pair h hp ha x i t
    have := linked_pair h hp hb y i t
    grind
  | triangle _ _ _ hp ha hb pa pb ab x y w _ =>
    apply twin cheap (fits_price (double_fit v hp ha hb pa pb ab _) (triangle_price rfl rfl))
      (by decide +kernel)
    intro i t
    have := linked_pair h hp ha x i t
    have := linked_pair h hp hb y i t
    have := linked_pair h ha hb w i t
    grind
  | star arms =>
    obtain ⟨p,a,b,c,hp,ha,hb,hc,_,_,_,ab,ac,bc,x,y,w,_⟩ := arms
    apply twin cheap (fan_price v hp ha hb hc ab ac bc _) (by decide +kernel)
    intro i t
    have := linked_pair h hp ha x.1 i t
    have := linked_pair h hp hb y.1 i t
    have := linked_pair h hp hc w.1 i t
    grind

end NDCSGeneral.Q3.Thirteen
