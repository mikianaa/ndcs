import NDCSGeneral.Q3.CrossCombine
import NDCSGeneral.Q3.CrossTable
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {A B C U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}

def Once (U : ListAt) (e : Nat) := ∀ n, edge (lifted U) n → n=e
def ExceptPair (U : ListAt) (k : Scheme) (f : Nat → Nat) :=
  ∀ p L, Leaf p → (∀ i ∈ L, Leaf i) → U (List.foldl Nat.mul p L) → 2 ≤ L.length →
    Legal k L.length (f p + (L.map f).sum)

def bumpPair (d e n : Nat) (S : Trials) :=
  if d=0 then (S.filter fun q => n*q == e).length else if d=1 ∧ n=e then 1 else 0

theorem bump_cons (d e n p : Nat) (S : Trials) :
    bumpPair d e n (p::S) = bumpPair d e n S + bumpPair (d+1) e (n*p) S := by
  by_cases l : d=0
  · subst d
    by_cases u : n*p=e <;> simp [bumpPair,u,Nat.add_comm]
  simp [bumpPair,l]

theorem backed (f : Nat → Nat) (h : ∀ L : Trials, L.Sublist S →
    U (L.foldl Nat.mul n) → Legal k (d+L.length) (w+(L.map f).sum) ∨
      (d+L.length=1 ∧ L.foldl Nat.mul n=e)) :
    capacity (indicator U) S n ≤ tally k 0 (S.map f) d w + bumpPair d e n S := by
  induction S generalizing n d w with
  | nil =>
    rw [capacity,List.map_nil,tally]
    by_cases v : U n
    · apply Nat.le_trans (bit_le _)
      have x : Legal k d w ∨ (d=1 ∧ n=e) := by simpa using h [] .slnil v
      rcases x with x|⟨rfl,rfl⟩
      · exact Nat.le_trans (count_pos x) (Nat.le_add_right ..)
      simp [bumpPair]
    rw [indicator,bit,if_neg v]; exact Nat.zero_le _
  | cons p S ih =>
    have x := ih (fun L m => h L (m.cons p))
    have y := ih (n := n*p) (d := d+1) (w := w+f p) (by
      intro L m v
      have a := h (p::L) (m.cons_cons p) v
      simp only [List.length_cons,List.map_cons,List.sum_cons,List.foldl_cons] at a
      rw [←Nat.add_assoc w,Nat.add_comm L.length,←Nat.add_assoc] at a
      exact a)
    rw [capacity,List.map_cons,tally,bump_cons]; omega

theorem restore_edge (o : Solid U) (z : NoOne U) (u : Once U e)
    (fit : ExceptPair U k f) (pay : Priced (price k f) j) :
    Priced (chargeU U) (j+125*10^33) := by
  apply price_add pay (pair_price_of e)
  intro p hp S ps
  have v := backed (k := k) (d := 0) (n := p) (w := f p) (e := e) (S := S) (U := U) f (by
    intro L m t
    rw [Nat.zero_add]
    have a := positive z hp t
    have b := fun i x => ps i (m.subset x)
    by_cases l : L.length=1
    · exact .inr ⟨l,u _ (edge_one o ⟨hp,b⟩ t l)⟩
    exact .inl (fit _ _ hp b t (by omega)))
  simp only [bumpPair,↓reduceIte] at v
  simp only [chargeU,price,amount,List.length_map,Nat.zero_add,thrice,pairFee]
  omega

theorem linked_pair (h : Linked A B) (hp : Leaf p) (ha : Leaf a) (x : A (p*a))
    (n : Nat) (t : B n) : p ∣ n ∨ a ∣ n := by
  by_cases d : p ∣ n
  · exact .inl d
  have v := h _ _ x t
  rw [Nat.gcd_mul_right_left_of_gcd_eq_one (Atom.coprime ⟨hp.ordinary.1,hp.2⟩ d)] at v
  exact .inr (ha.dvd_of_gcd v)

theorem flip_link (h : Linked A B) : Linked B A :=
  fun i j t u => by rw [Nat.gcd_comm]; exact h _ _ u t

def PairHit (U : ListAt) (p a : Nat) := ∀ n, U n → p ∣ n ∨ a ∣ n

theorem hit_two (h : For i L) (hp : Leaf p) (ha : Leaf a) (m : p ∣ L.foldl Nat.mul i ∨ a ∣ L.foldl Nat.mul i) :
    1 ≤ paint [p,a] [] i + (L.map (paint [p,a] [])).sum := by
  rcases m with u|u
  · exact Nat.le_trans (paint_lo (by simp : p ∈ [p,a]) []) (one (occurs h hp u) _)
  exact Nat.le_trans (paint_lo (by simp : a ∈ [p,a]) []) (one (occurs h ha u) _)

theorem hit_price (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (m : PairHit U p a) :
    Priced (chargeU U) (1330*10^33) := by
  apply fits_price _ (cross_meet (A := [p,a]) (B := []) rfl rfl)
  intro i L hi ps x
  exact .inl ⟨positive z hi x,hit_two ⟨hi,ps⟩ hp ha (m _ x)⟩

theorem fork_hit (h : For i L) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b)
    (m : p ∣ L.foldl Nat.mul i ∨ (a ∣ L.foldl Nat.mul i ∧ b ∣ L.foldl Nat.mul i)) :
    2 ≤ paint [a,b] [p] i + (L.map (paint [a,b] [p])).sum := by
  let g := paint [a,b] [p]
  rcases m with v|⟨v,u⟩
  · have x : 4 ≤ g p := paint_hi (by simp) _
    exact Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans x (one (occurs h hp v) g))
  have x : 1 ≤ g a := paint_lo (by simp) _
  have y : 1 ≤ g b := paint_lo (by simp) _
  exact Nat.le_trans (Nat.add_le_add x y) (two (occurs h ha v) (occurs h hb u) ab g)

theorem two_arms (z : NoOne U) (hp : Leaf p) (ha : Leaf a) (hb : Leaf b) (ab : a ≠ b)
    (m : ∀ n, U n → p ∣ n ∨ a ∣ n ∧ b ∣ n) : Priced (chargeU U) (1032*10^33) := by
  apply fits_price _ (cross_dual (A := [a,b]) (B := [p]) rfl rfl)
  intro i L hi ps x
  exact .inl ⟨positive z hi x,fork_hit ⟨hi,ps⟩ hp ha hb ab (m _ x)⟩

end NDCSGeneral.Q3.Thirteen
