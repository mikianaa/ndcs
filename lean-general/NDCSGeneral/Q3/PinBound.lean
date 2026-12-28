import NDCSGeneral.Q3.PinCards
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
variable {A B C D U : ListAt} {p a b c i j n e d w : Nat} {S L : Trials} {k : Scheme} {f : Nat → Nat}


theorem specific (h : Fits U k f) (hp : Leaf p) (ps : ∀ i ∈ S, Leaf i) :
    capacity (indicator U) S p ≤ tally k 0 (S.map f) 0 (f p) :=
  tally_bound f (fun L l m => by rw [Nat.zero_add]; exact h p L hp (fun i v => ps i (l.subset v)) m)

theorem cap_indicator (C : ListAt) (S : Trials) (p : Nat) :
    capacity (indicator C) S p ≤ 2^S.length := by
  simpa using capacity_limit (w := indicator C) (fun _ => bit_le _) S p

theorem lose_indicator (m : ¬C p) (S : Trials) :
    capacity (indicator C) S p + 1 ≤ 2^S.length :=
  omit_pivot (fun _ => bit_le _) (by simp [bit,m]) S

theorem direct {k : Pin.Kind} (u : Fits A k.left f) (v : Fits B k.right f)
    (m : ∀ p, Leaf p → C p → k.min ≤ f p) (cost : Priced (Pin.price k f) w) :
    Priced (rowFee (lists A B C)) w := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pr_le _)) cost
  intro i hi S ps
  have x := specific u hi ps
  have y := specific v hi ps
  have z : capacity (indicator C) S i + Pin.loss k (f i) ≤ 2^S.length := by
    unfold Pin.loss
    split
    · next h => exact lose_indicator (fun t => Nat.not_le_of_gt h (m i hi t)) S
    simpa using cap_indicator C S i
  simp only [rowFee,lists_cap,Pin.price,Pin.amount,List.length_map,Nat.zero_add]
  omega

theorem double_bound (hp : Leaf p) (ha : Leaf a) (pa : p ≠ a)
    (m : Pinned U p) (n : Pinned U a) :
    Fits U Pin.doubleQ.k.left (paint [p,a] []) := by
  intro i L hi ps t
  have x : For i L := ⟨hi,ps⟩
  have z : NoOne U := by
    intro j hj g
    exact pa ((leaf_eq hp hj (m _ g)).trans (leaf_eq ha hj (n _ g)).symm)
  refine .inl ⟨positive z hi t,?_⟩
  exact Nat.le_trans (Nat.add_le_add (paint_lo (by simp) _) (paint_lo (by simp) _))
    (two (occurs x hp (m _ t)) (occurs x ha (n _ t)) pa (paint [p,a] []))

theorem double_paid (hp : Leaf p) (ha : Leaf a) (lp : 7 ≤ p) (la : 7 ≤ a) (pa : p ≠ a)
    (m : Pinned A p) (n : Pinned A a) (r : Pinned B p) (s : Pinned B a)
    (t : ∀ i, Leaf i → C i → i=p ∨ i=a) :
    Priced (rowFee (lists A B C)) (900*10^33) := by
  apply direct (k := Pin.doubleQ.k) (double_bound hp ha pa m n) (double_bound hp ha pa r s)
    _ (Pin.double_price lp la)
  intro i hi x
  exact paint_lo (List.mem_cons.mpr ((t i hi x).imp id (fun e => by simp [e]))) _

theorem mix_paid (hp : Leaf p) (ha : Leaf a) (lp : 7 ≤ p) (la : 11 ≤ a) (pa : p ≠ a)
    (z : NoOne A) (m : Pinned A p) (n : Pinned A a) (s : Pinned B a)
    (t : ∀ i, Leaf i → C i → i=a) :
    Priced (rowFee (lists (dropOne B a) A C)) (912*10^33) := by
  apply direct (k := Pin.mixQ.k) _ _ _ (Pin.mix_price lp la)
  · intro i L hi ps x
    exact .inl ⟨positive (drop_none ha s) hi x,Nat.le_trans (paint_hi (by simp : a ∈ [a]) [p])
      (one (occurs ⟨hi,ps⟩ ha (s _ x.1)) _)⟩
  · intro i L hi ps x
    have g : For i L := ⟨hi,ps⟩
    exact .inl ⟨positive z hi x,Nat.le_trans
      (Nat.add_le_add (paint_lo (by simp) _) (paint_hi (by simp) _))
      (two (occurs g hp (m _ x)) (occurs g ha (n _ x)) pa (paint [p] [a]))⟩
  intro i hi x
  exact paint_hi (by simp [t i hi x]) _

end NDCSGeneral.Q3.Thirteen
