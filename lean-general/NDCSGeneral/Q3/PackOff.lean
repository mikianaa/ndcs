import NDCSGeneral.Q3.WeakSlot

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 3000000
variable {s : Family} {b r z : Int} {p q n : Nat}

theorem no_third (no : ¬∃ p, Pair s b p) (hq : Leaf q) : ¬Tagged s b r 3 q := by
  intro x
  apply no
  refine ⟨q,hq,x.2.1.1,x.2.2.1.1,x.2.2.1.2.1 (by decide),?_⟩
  intro e
  exact x.2.2.2 (restrict (Nat.dvd_mul_left q 3) e.symm)

theorem pinned_odd (cl : Clean s) (hq : Leaf q) (u : Slot s b r 3 q) :
    BelowB s b r q := fun _ v => hq.dvd_of_gcd
  (v.2.elim (fun a => bb cl hq.ordinary u a) (fun a => bc cl hq.ordinary u a))

theorem force_odd (l : LocalData s b) (g : Good s b r) (cov : Covers s)
    (u : BelowA s b 5) (z : ¬Slot s b r 6 5) : ∃ q, Leaf q ∧ Slot s b r 3 q := by
  apply Classical.byContradiction
  intro none
  have w : WeakRow s b r := ⟨l,g,fun p hp t => none ⟨p,hp,t⟩,u,z⟩
  have na : ¬Tagged s b r 1 5 := fun t => l.no2p 5 leaf5 t.2.2.1.1 (t.2.2.1.2.1 (by decide))
  obtain ⟨q,hq,x⟩ := force_b l.clean g na u cov
  exact weak_singleton s b r w ⟨q,hq,x.2.resolve_left (w.noB q hq)⟩ cov

theorem odd_impossible (l : LocalData s b) (g : Good s b r) (cov : Covers s)
    (no : ¬∃ p, Pair s b p) (u : BelowA s b 5) (hq : Leaf q) (ne : 5 ≠ q)
    (x : Slot s b r 3 q) : False := by
  have na : ¬Tagged s b r 1 5 := fun t => l.no2p 5 leaf5 t.2.2.1.1 (t.2.2.1.2.1 (by decide))
  have v := pinned_odd l.clean hq x
  have nc : ¬Tagged s b r 3 q := no_third no hq
  have aq := no_leaf_a (r := r) u leaf5 ne hq
  have a := only_base na (no_leaf_b v leaf5 ne hq)
  have c := pivot_ac nc aq
  by_cases e : q=7
  · subst q
    exact marked_small cov g (.inl ⟨by omega,c,four _ _ _ _,fun _ m d => low_pair u v m d,
      by simp,two_b v,three_a u,four _ _ _⟩)
  have f : 11 ≤ q := by have := tiers hq; omega
  exact marked_large cov g hq f (.inl ⟨by omega,c,four _ _ _ _,
    fun _ m d => Nat.le_trans (low_pair u v m d) (by decide),
    fun _ _ m d => Nat.lt_succ_of_le (low_pair u v m d),two_b v,three_a u,four _ _ _⟩)

theorem pack_free (l : LocalData s b) (cov : Covers s) (no : ¬∃ p, Pair s b p) :
    ¬BelowA s b 5 := by
  intro u
  obtain ⟨r,hr,ne⟩ := another_row s (s.a 15)
  have z : ¬Slot s b r 6 5 := by
    intro t
    by_cases m : s.mem 15
    · apply no
      refine ⟨5,leaf5,m,t.1,t.2.1 (by decide),?_⟩
      intro e
      have d : InClass (s.a 15) 3 (s.a 30) := restrict (by decide : 3 ∣ 15) e.symm
      exact ne (Eq.trans (Eq.symm d) (t.2.2 (by decide)))
    obtain ⟨j,hj,k⟩ := another_row s r
    have g : Good s b j := ⟨l.parity,hj,fun a => l.no6 a.1 (a.2.1 (by decide))⟩
    have d : ¬Slot s b j 6 5 := fun h => k ((t.2.2 (by decide)).symm.trans (h.2.2 (by decide)))
    obtain ⟨q,hq,x⟩ := force_odd l g cov u d
    have nq : 5 ≠ q := by rintro rfl; exact m x.1
    exact odd_impossible l g cov no u hq nq x
  have g : Good s b r := ⟨l.parity,hr,fun a => l.no6 a.1 (a.2.1 (by decide))⟩
  obtain ⟨q,hq,x⟩ := force_odd l g cov u z
  have nq : 5 ≠ q := by rintro rfl; exact ne (x.2.2 (by decide))
  exact odd_impossible l g cov no u hq nq x

end NDCSGeneral.Q3.Twelve
