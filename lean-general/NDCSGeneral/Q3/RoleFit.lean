import NDCSGeneral.Q3.RoleCards

namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {U : ListAt} {p a b c i j : Nat} {f : Nat → Nat} {L : Trials}

def Solid (U : ListAt) := ∀ n, U n → Ordinary n

theorem high_fit (o : Solid U) (z : NoOne U)
    (np : ∀ n, ¬edge (lifted U) n) (nt : ∀ n, U n → ¬ThreeSet n) :
    Fits U highQ.k (paint [] []) := by
  intro p L hp ps m
  have := positive z hp m
  have : L.length ≠ 1 := fun e => np _ (edge_one o ⟨hp,ps⟩ m e)
  have : L.length ≠ 2 := fun e => nt _ m (four_high o ⟨hp,ps⟩ m e)
  exact .inr (.inr ⟨by omega,Nat.zero_le _⟩)

theorem triple_fit (o : Solid U) (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (np : ∀ n, ¬edge (lifted U) n) (all : ∀ n, U n → p ∣ n ∨ a ∣ n ∨ b ∣ n) :
    Fits U tripleQ.k (paint [p,a,b] []) := by
  intro q L hq ps m
  have := positive z hq m
  have : L.length ≠ 1 := fun e => np _ (edge_one o ⟨hq,ps⟩ m e)
  refine .inr (.inl ⟨by omega,?_⟩)
  have t : For q L := ⟨hq,ps⟩
  rcases all _ m with v|v|v
  · exact Nat.le_trans (paint_lo (by simp : p ∈ [p,a,b]) []) (one (occurs t hp v) _)
  · exact Nat.le_trans (paint_lo (by simp : a ∈ [p,a,b]) []) (one (occurs t ha v) _)
  exact Nat.le_trans (paint_lo (by simp : b ∈ [p,a,b]) []) (one (occurs t hb v) _)

theorem paired (h : For i L) (hp : Leaf p) (ha : Leaf a) (pa : p ≠ a)
    (e : L.foldl Nat.mul i = p*a) (f : Nat → Nat) :
    f p + f a ≤ f i + (L.map f).sum :=
  two (occurs h hp (e.symm ▸ Nat.dvd_mul_right ..))
    (occurs h ha (e.symm ▸ Nat.dvd_mul_left ..)) pa f

theorem pair_fit (o : Solid U) (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (pa : p ≠ a)
    (only : ∀ n, edge (lifted U) n → n = p*a)
    (all : ∀ n, U n → p ∣ n ∨ a ∣ n) : Fits U pairQ.k (paint [p,a] []) := by
  intro i L hi ps m
  have t : For i L := ⟨hi,ps⟩
  have x := positive z hi m
  by_cases l : L.length = 1
  · have g := paired t hp ha pa (only _ (edge_one o t m l)) (paint [p,a] [])
    exact .inl ⟨x,Nat.le_trans (Nat.add_le_add (paint_lo (by simp) _) (paint_lo (by simp) _)) g⟩
  refine .inr (.inl ⟨by omega,?_⟩)
  rcases all _ m with v|v
  · exact Nat.le_trans (paint_lo (by simp : p ∈ [p,a]) []) (one (occurs t hp v) _)
  exact Nat.le_trans (paint_lo (by simp : a ∈ [p,a]) []) (one (occurs t ha v) _)

theorem fork_fit (o : Solid U) (z : NoOne U)
    (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
    (only : ∀ n, edge (lifted U) n → n = p*a ∨ n = p*b)
    (all : ∀ n, U n → p ∣ n ∨ a ∣ n ∧ b ∣ n) : Fits U forkQ.k (paint [a,b] [p]) := by
  intro i L hi ps m
  have t : For i L := ⟨hi,ps⟩
  have x := positive z hi m
  let g := paint [a,b] [p]
  have center : 4 ≤ g p := paint_hi (by simp) _
  have left : 1 ≤ g a := paint_lo (by simp) _
  have right : 1 ≤ g b := paint_lo (by simp) _
  by_cases l : L.length = 1
  · apply Or.inl; refine ⟨x,?_⟩
    rcases only _ (edge_one o t m l) with e|e
    · exact Nat.le_trans (Nat.add_le_add center left) (paired t hp ha pa e g)
    exact Nat.le_trans (Nat.add_le_add center right) (paired t hp hb pb e g)
  refine .inr (.inl ⟨by omega,?_⟩)
  rcases all _ m with v|⟨v,u⟩
  · exact Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans center (one (occurs t hp v) g))
  exact Nat.le_trans (Nat.add_le_add left right) (two (occurs t ha v) (occurs t hb u) ab g)

theorem double_fit (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (pa : p ≠ a) (pb : p ≠ b) (ab : a ≠ b)
    (all : ∀ n, U n → (p ∣ n ∧ a ∣ n) ∨ (p ∣ n ∧ b ∣ n) ∨ (a ∣ n ∧ b ∣ n)) :
    Fits U triangleQ.k (paint [p,a,b] []) := by
  intro i L hi ps m
  have t : For i L := ⟨hi,ps⟩
  let g := paint [p,a,b] []
  have center : 1 ≤ g p := paint_lo (by simp) _
  have left : 1 ≤ g a := paint_lo (by simp) _
  have right : 1 ≤ g b := paint_lo (by simp) _
  refine .inl ⟨positive z hi m,?_⟩
  rcases all _ m with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact Nat.le_trans (Nat.add_le_add center left) (two (occurs t hp u) (occurs t ha v) pa g)
  · exact Nat.le_trans (Nat.add_le_add center right) (two (occurs t hp u) (occurs t hb v) pb g)
  exact Nat.le_trans (Nat.add_le_add left right) (two (occurs t ha u) (occurs t hb v) ab g)

def Fan (U : ListAt) (p a b c : Nat) :=
  ∀ n, U n → p ∣ n ∨ (a ∣ n ∧ b ∣ n ∧ c ∣ n)

theorem star_fit (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (hc : Leaf c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : Fan U p a b c) : Fits U starQ.k (paint [a,b,c] [p]) := by
  intro i L hi ps m
  have t : For i L := ⟨hi,ps⟩
  let g := paint [a,b,c] [p]
  rcases all _ m with v|⟨v,u,r⟩
  · exact .inl ⟨positive z hi m,Nat.le_trans (paint_hi (by simp : p ∈ [p]) [a,b,c]) (one (occurs t hp v) g)⟩
  obtain ⟨le,len⟩ := three (occurs t ha v) (occurs t hb u) (occurs t hc r) ab ac bc g
  have x : 1 ≤ g a := paint_lo (by simp) _
  have y : 1 ≤ g b := paint_lo (by simp) _
  have w : 1 ≤ g c := paint_lo (by simp) _
  rw [List.length_cons] at len
  exact .inr (.inl ⟨by omega,Nat.le_trans (Nat.add_le_add (Nat.add_le_add x y) w) le⟩)

end NDCSGeneral.Q3.Thirteen
