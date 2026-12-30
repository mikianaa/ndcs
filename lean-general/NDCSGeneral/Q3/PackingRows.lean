import NDCSGeneral.Q3.LiteralRows
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Nine Ten Twelve
set_option maxHeartbeats 4000000
variable {s : Family} {b r z : Int} {p q j n : Nat}


theorem empty_even (l : LocalData s b) (cov : Covers s) (g : Good s b r)
    (v : NoOne (EvenList s b r)) : OddList s b r 5 := by
  have a : Meet (Tagged s b r 1) := fun _ _ x y => aa l.clean x.1 x.2.2.1 y.2.2.1
  have d : Meet (OddList s b r) := fun _ _ x y => bb l.clean x.1 x.2 y.2
  have h : Linked (Tagged s b r 1) (EvenList s b r) :=
    fun _ _ x y => ac l.clean x.1 x.2.2.1 y.2
  have k : Linked (OddList s b r) (EvenList s b r) :=
    fun _ _ x y => bc l.clean x.1 x.2 y.2
  have o : Solid (Tagged s b r 1) := fun _ m => m.1
  have t : Solid (EvenList s b r) := fun _ m => m.1
  by_cases sgl : ∃ p, Leaf p ∧ OddList s b r p
  · obtain ⟨p,hp,x⟩ := sgl
    by_cases e : p=5
    · exact e ▸ x
    exact (single_row cov g (reverse_lists (literal_dom s b r)) hp (by have := tiers hp; omega)
      (fun _ m => hp.dvd_of_gcd (d _ _ x m)) (local_none l) (intersecting o (local_none l) a)
      v (fun _ m => hp.dvd_of_gcd (k _ _ x m)) h).elim
  exact (twins_contra cov g (literal_dom s b r) (twin_cross o (local_none l) t v h a)
    (twin_cross (fun _ m => m.1) (fun i hi x => sgl ⟨i,hi,x⟩) t v k d)).elim

theorem every_even (l : LocalData s b) (h : OffFive s b) (no : ¬∃ p, Pair s b p)
    (cov : Covers s) (g : Good s b r) : ∃ p, Leaf p ∧ EvenList s b r p := by
  apply Classical.byContradiction
  intro e
  have odd := empty_even l cov g (fun i hi x => e ⟨i,hi,x⟩)
  have v := pinned_odd l.clean leaf5 odd.2
  obtain ⟨j,hj,ne⟩ := another_row s (s.a 15)
  by_cases x : ∃ q, Leaf q ∧ EvenList s b j q
  · obtain ⟨q,hq,y⟩ := x
    have u := forced_a l.clean hq y.2
    have w := from_seven h hq y
    by_cases f : q = 7
    · subst q
      exact no_seven_five cov g u (local_none l 7 hq) v (no_third no leaf5)
    exact reverse_other cov g hq (by have := tiers hq; omega) u (local_none l q hq) v (no_third no leaf5)
  have y := empty_even l cov (local_row l hj) (fun i hi t => x ⟨i,hi,t⟩)
  exact ne (y.2.2.2 (by decide))

theorem pinA (l : LocalData s b) (hp : Leaf p) (x : EvenList s b z p) :
    Pinned (Tagged s b r 1) p := fun _ t => forced_a l.clean hp x.2 _ (tagA_row t)

theorem pinO (l : LocalData s b) (hp : Leaf p) (x : EvenList s b r p) :
    Pinned (OddList s b r) p := fun _ t => c_singleton l.clean hp x.2 t.1 (.inr t.2)

theorem distinct_row (l : LocalData s b) (h : OffFive s b) (no : ¬∃ p, Pair s b p)
    (cov : Covers s) (g : Good s b r)
    (hp : Leaf p) (hq : Leaf q) (lt : p < q)
    (x : EvenList s b z p) (y : EvenList s b r q) : False := by
  have lp := from_seven h hp x
  have lq : 11 ≤ q := by have := tiers hq; omega
  by_cases two : ∃ a, Leaf a ∧ EvenList s b r a ∧ q ≠ a
  · obtain ⟨a,ha,u,qa⟩ := two
    have la := from_seven h ha u
    by_cases three : ∃ c, Leaf c ∧ EvenList s b r c ∧ q ≠ c ∧ a ≠ c
    · obtain ⟨c,hc,w,qc,ac⟩ := three
      have paid := three_paid hq ha hc (by omega) la (from_seven h hc w) qa qc ac
        (pinA (r := r) l hq y) (pinA l ha u) (pinA l hc w) (pinO l hq y)
        (pinO l ha u) (pinO l hc w) (no_small (r := r) h)
      exact contradiction3 cov g (lists_max _ _ _) (literal_dom s b r) (triple_price_of paid)
        (by decide +kernel)
    have all (i) (hi : Leaf i) (m : EvenList s b r i) : i=q ∨ i=a := by
      by_cases e : i=q
      · exact .inl e
      exact .inr (Classical.byContradiction fun f => three ⟨i,hi,m,Ne.symm e,Ne.symm f⟩)
    have paid := double_paid hq ha (by omega) la qa (pinA (r := r) l hq y) (pinA l ha u)
      (pinO l hq y) (pinO l ha u) all
    exact contradiction3 cov g (lists_max _ _ _) (literal_dom s b r) (triple_price_of paid)
      (by decide +kernel)
  have all (i) (hi : Leaf i) (m : EvenList s b r i) : i=q :=
    Classical.byContradiction fun f => two ⟨i,hi,m,Ne.symm f⟩
  have paid := mix_paid hp hq lp lq (by omega) (local_none (r := r) l) (pinA l hp x)
    (pinA l hq y) (pinO l hq y) all
  exact contradiction3 cov g (lists_max _ _ _) (literal_drop l no hq y) (triple_price_of paid)
    (by decide +kernel)

theorem packing (s : Family) (b : Int) (l : LocalData s b) (h : OffFive s b)
    (cov : Covers s) : ∃ p, Pair s b p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,g⟩ := good_exists s l.parity
  obtain ⟨r,hr,ne⟩ := another_row s z
  have m := local_row l hr
  obtain ⟨p,hp,x⟩ := every_even l h no cov g
  obtain ⟨q,hq,y⟩ := every_even l h no cov m
  have d : p ≠ q := by
    rintro rfl
    exact ne ((x.2.2.2 (by decide)).symm.trans (y.2.2.2 (by decide)))
  by_cases e : p < q
  · exact distinct_row l h no cov m hp hq e x y
  exact distinct_row l h no cov g hq hp (by omega) y x

theorem packing_full (s : Family) (b : Int) (l : LocalData s b) (cov : Covers s) :
    ∃ p, Pair s b p :=
  Classical.byContradiction fun no => no (packing s b l (off_five l.clean (pack_free l cov no)) cov)

end NDCSGeneral.Q3.Thirteen
