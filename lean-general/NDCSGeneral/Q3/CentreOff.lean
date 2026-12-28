import NDCSGeneral.Q3.ForceRow
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 3000000
variable {s : Family} {b r z : Int} {i n p q : Nat}

theorem pinned (cl : Clean s) (ns : NoSix s) (hq : Leaf q)
    (u : Tagged s b r 2 q) : BelowB s b r q :=
  fun _ v => hq.dvd_of_gcd (tagB_inter cl ns u v)

theorem forced_a (cl : Clean s) (hp : Leaf p) (c : Slot s b r 6 p) :
    BelowA s b p := by
  intro i t
  apply hp.dvd_of_gcd
  rw [Nat.gcd_comm]
  exact ac cl t.1 t.2.2.1 c

theorem no_leaf_a (u : BelowA s b p) (hp : Leaf p) (ne : p ≠ q) (hq : Leaf q) :
    ¬Tagged s b r 1 q := fun x => ne ((hq.2 _ (u _ (tagA_row x))).resolve_left
      (Nat.ne_of_gt hp.ordinary.1))

theorem no_leaf_b (v : BelowB s b r q) (hp : Leaf p) (ne : p ≠ q) (hq : Leaf q) :
    ¬Tagged s b r 2 p := fun x => ne.symm ((hp.2 _ (v _ x)).resolve_left
      (Nat.ne_of_gt hq.ordinary.1))

theorem low_pair (u : BelowA s b p) (v : BelowB s b r q) (a : ¬p ∣ n)
    (d : ¬q ∣ n) : mass4 s b r n ≤ 1 :=
  only_base (fun x => a (u _ (tagA_row x))) (fun x => d (v _ x))

theorem two_b (v : BelowB s b r q) (n : Nat) (a : ¬q ∣ n) : mass4 s b r n ≤ 2 := by
  have x : ¬Tagged s b r 2 n := fun t => a (v _ t)
  have y : ¬Tagged s b r 3 n := fun t => x (tagC_sub t)
  by_cases c : Tagged s b r 0 n <;> by_cases d : Tagged s b r 1 n <;>
    simp [mass4,copies,count,x,y,c,d]

theorem three_a (u : BelowA s b p) (n : Nat) (a : ¬p ∣ n) : mass4 s b r n ≤ 3 := by
  have x : ¬Tagged s b r 1 n := fun t => a (u _ (tagA_row t))
  by_cases c : Tagged s b r 0 n <;> by_cases d : Tagged s b r 2 n <;>
    by_cases e : Tagged s b r 3 n <;> simp [mass4,copies,count,x,c,d,e]

theorem no_seven_five (cov : Covers s) (g : Good s b r) (u : BelowA s b 7)
    (na : ¬Tagged s b r 1 7) (v : BelowB s b r 5) (nc : ¬Tagged s b r 3 5) : False :=
  reverse_small cov g ⟨by
    have := only_base na (no_leaf_b v Cells.leaf_seven (by decide) leaf5)
    omega, pivot_ac nc (no_leaf_a u Cells.leaf_seven (by decide) leaf5),
    four _ _ _ _,fun _ a d => low_pair u v a d,by simp,two_b v,three_a u,four _ _ _⟩

theorem no_five_other (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (g : Good s b r) (u : BelowA s b 5) (na : ¬Tagged s b r 1 5)
    (hq : Leaf q) (ne : 5 ≠ q) (x : Tagged s b r 2 q) : False := by
  have v := pinned cl ns hq x
  have aq := no_leaf_a (r := r) u leaf5 ne hq
  have nc : ¬Tagged s b r 3 q := by
    intro c
    have star : Through s b r q := fun _ d => low_pair (forced_a cl hq c.2.2.1) v d d
    rcases tiers hq with e|rfl|e|e
    · omega
    · obtain ⟨i,d,t⟩ := seven_free cov g hq star (three_a u 7 (by decide)) leaf5 (by decide)
      exact miss_mul leaf5 hq (by decide) d (u _ (tagA_row t))
    · exact no_large_star cov g hq (by omega) star
    exact no_large_star cov g hq (by omega) star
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

theorem centre_free (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (no : ¬AtFive s b) (focus : Focus s b) (hb : Parity s b) : ¬BelowA s b 5 := by
  intro u
  have f (z : Int) (g : Good s b z) : Tagged s b z 2 5 := by
    have na : ¬Tagged s b z 1 5 := fun t => no (tagA_five.mp t)
    obtain ⟨q,hq,x⟩ := force_b cl g na u cov
    have e : 5=q := Classical.byContradiction fun ne => no_five_other cov cl ns g u na hq ne x
    exact e.symm ▸ x
  obtain ⟨z,g⟩ := good_exists s hb
  obtain ⟨r,a,ne⟩ := another_row s z
  exact ne (focus.2.1 z r g (focus.1 _ a) 5 leaf5 (f z g) (f r (focus.1 _ a)))

end NDCSGeneral.Q3.Twelve
