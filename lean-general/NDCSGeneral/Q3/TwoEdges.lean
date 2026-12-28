import NDCSGeneral.Q3.CrossEdges
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


def Trim (U : ListAt) (w : Nat) :=
  ∃ k f, ExceptPair U k f ∧ Priced (price k f) w

theorem trimmed (o : Solid U) (z : NoOne U) (u : ∀ n, ¬edge (lifted U) n)
    (fit : Trim U w) : Priced (chargeU U) w := by
  obtain ⟨k,f,x,y⟩ := fit
  apply fits_price _ y
  intro i L hi ps m
  have := positive z hi m
  have : L.length ≠ 1 := fun e => u _ (edge_one o ⟨hi,ps⟩ m e)
  exact x i L hi ps m (by omega)

theorem restored (o : Solid U) (z : NoOne U) (u : Once U e)
    (fit : Trim U w) : Priced (chargeU U) (w+125*10^33) := by
  obtain ⟨k,f,x,y⟩ := fit
  exact restore_edge o z u x y

theorem trim_fork (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b)
    (x : PairHit U p a) (y : PairHit U p b) : Trim U (614*10^33) := by
  refine ⟨_,_,?_,cross_tight (A := [a,b]) (B := [p]) rfl rfl⟩
  intro i L hi ps m l
  exact .inr (.inl ⟨l,fork_hit ⟨hi,ps⟩ hp ha hb ab (by have := x _ m; have := y _ m; grind)⟩)

theorem two_edges (h : Linked C U) (x : edge (lifted C) i) (y : edge (lifted C) j)
    (ne : i ≠ j) : Trim U (614*10^33) := by
  obtain ⟨m,p,a,hp,ha,_,rfl⟩ := x
  obtain ⟨t,b,c,hb,hc,_,rfl⟩ := y
  have l := linked_pair h hp ha m.1
  have r := linked_pair h hb hc t.1
  by_cases pb : p=b
  · subst b; exact trim_fork hp ha hc (by rintro rfl; contradiction) l r
  by_cases pc : p=c
  · subst c; rw [Nat.mul_comm b] at ne
    exact trim_fork hp ha hb (by rintro rfl; contradiction) l (fun n g => (r n g).symm)
  by_cases ab : a=b
  · subst b; rw [Nat.mul_comm p] at ne
    exact trim_fork ha hp hc (by rintro rfl; contradiction) (fun n g => (l n g).symm) r
  by_cases ac : a=c
  · subst c
    exact trim_fork ha hp hb (by rintro rfl; contradiction) (fun n g => (l n g).symm)
      (fun n g => (r n g).symm)
  refine ⟨_,_,?_,cross_square (A := [p,a,b,c]) (B := []) rfl rfl⟩
  intro i L hi ps s len
  have v : For i L := ⟨hi,ps⟩
  let g := paint [p,a,b,c] []
  have x : 1 ≤ g p := paint_lo (by simp) _
  have y : 1 ≤ g a := paint_lo (by simp) _
  have z : 1 ≤ g b := paint_lo (by simp) _
  have w : 1 ≤ g c := paint_lo (by simp) _
  refine .inr (.inl ⟨len,?_⟩)
  rcases l _ s with u|u <;> rcases r _ s with d|d
  · exact Nat.le_trans (Nat.add_le_add x z) (two (occurs v hp u) (occurs v hb d) pb g)
  · exact Nat.le_trans (Nat.add_le_add x w) (two (occurs v hp u) (occurs v hc d) pc g)
  · exact Nat.le_trans (Nat.add_le_add y z) (two (occurs v ha u) (occurs v hb d) ab g)
  exact Nat.le_trans (Nat.add_le_add y w) (two (occurs v ha u) (occurs v hc d) ac g)

def Hits (U : ListAt) (p a b : Nat) := ∀ n, U n → p ∣ n ∨ a ∣ n ∨ b ∣ n

theorem hit_three (h : For i L) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b)
    (m : p ∣ L.foldl Nat.mul i ∨ a ∣ L.foldl Nat.mul i ∨ b ∣ L.foldl Nat.mul i) :
    1 ≤ paint [p,a,b] [] i + (L.map (paint [p,a,b] [])).sum := by
  rcases m with v|v|v
  · exact Nat.le_trans (paint_lo (by simp : p ∈ [p,a,b]) []) (one (occurs h hp v) _)
  · exact Nat.le_trans (paint_lo (by simp : a ∈ [p,a,b]) []) (one (occurs h ha v) _)
  exact Nat.le_trans (paint_lo (by simp : b ∈ [p,a,b]) []) (one (occurs h hb v) _)

theorem trim_three (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (x : Hits U p a b) :
    Trim U singleLimit := by
  refine ⟨_,_,?_,triple_price (A := [p,a,b]) (B := []) rfl rfl⟩
  intro i L hi ps s len
  exact .inr (.inl ⟨len,hit_three ⟨hi,ps⟩ hp ha hb (x _ s)⟩)

end NDCSGeneral.Q3.Thirteen
