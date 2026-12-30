import NDCSGeneral.Q3.SevenElim

namespace NDCSGeneral.Q3.Nine
open Sieve DP Three Forward
set_option maxHeartbeats 2400000

variable {s : Family} {b z r : Int} {p q : Nat}

theorem shared_seven (cov : Covers s) (ne : z%3 ≠ r%3) (hp : Leaf 7)
    (g : Good s b z) (h : Good s b r) (u : Through s b z 7) (v : Through s b r 7)
    (i : ¬Tagged s b z 3 7) (j : ¬Tagged s b r 3 7) : False := by
  obtain ⟨n,hm⟩ := s.finite
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (hm i m) (by omega)
  have a := seven_low (k := 4) n cov g hp lim u (by decide) (by have := pivot_c i; omega)
  have c := seven_low (k := 4) n cov h hp lim v (by decide) (by have := pivot_c j; omega)
  have d := same_envelopes (τ := front) (f := added s b z) (g := added s b r)
    (fun t => Nat.add_le_add_left (four s b z (t*7)) 1)
    (fun t => Nat.add_le_add_left (four s b r (t*7)) 1)
    (fun t => by unfold added; have := tags_joint s b ne (t*7); omega) (skip n) []
  obtain ⟨⟨x,y,_⟩,w⟩ := price5_11 n
  change Small front (skip n) 1 32 at x
  change Small front (skip n) 3 1450 at y
  change Small front (skip n) 5 4372 at w
  unfold Small at x y w
  have ok := legal n
  rw [first] at ok
  have e : valid front (skip n) := by
    intro t m; apply ok
    simp only [skip,List.mem_cons] at m ⊢
    grind
  have := den_pos e
  omega

theorem unique_centre (cov : Covers s) (cl : Clean s) (ns : NoSix s) (no : ¬AtFive s b)
    (g : Good s b z) (h : Good s b r) (hp : Leaf p)
    (a : Tagged s b z 2 p) (c : Tagged s b r 2 p) : z%3 = r%3 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,i⟩ := shared_line cl ns ne hp a c
  obtain ⟨v,j⟩ := shared_line cl ns (Ne.symm ne) hp c a
  rcases tiers hp with rfl|rfl|e|e
  · exact shared_five cov no ne g h u v i j
  · exact shared_seven cov ne hp g h u v i j
  · exact no_large_star cov g hp (by omega) u
  exact no_large_star cov g hp (by omega) u

theorem through_free (cov : Covers s) (cl : Clean s) (good : Good s b z)
    (hp : Leaf 7) (star : Through s b z 7) (pivot : mass4 s b z 7 ≤ 3)
    (hq : Leaf q) (ne : q ≠ 7) (c : Slot s b r 6 q) : False := by
  obtain ⟨n,d,g⟩ := seven_free cov good hp star pivot hq ne
  apply miss_mul hq hp ne d
  apply hq.dvd_of_gcd
  rw [Nat.gcd_comm]
  exact ac cl g.1 g.2.2.1 c

def SevenData (s : Family) (b : Int) :=
  s.mem 7 ∧ s.a 21%3 = s.a 42%3 ∧ mass4 s b (s.a 21) 7 = 3 ∧
    Tagged s b (s.a 21) 3 7 ∧
    ∀ q, Leaf q → q ≠ 7 → (∃ i, ¬q ∣ i ∧ Tagged s b (s.a 21) 1 (i*7)) ∧
      ∀ r, ¬Slot s b r 6 q

theorem restrict_seven (cov : Covers s) (loc : LocalData s b) (h : Pair s b 7) :
    SevenData s b := by
  have g := pair_good loc h
  have star := pair_through loc.clean h
  have min := seven_three cov g h.1 star
  have na : ¬Tagged s b (s.a 21) 1 7 :=
    fun x => loc.no2p 7 h.1 x.2.2.1.1 (x.2.2.1.2.1 (by decide))
  have c : Tagged s b (s.a 21) 3 7 :=
    Classical.byContradiction fun t => Nat.not_le_of_gt min (pivot_ac t na)
  have u : Tagged s b (s.a 21) 2 7 := tagC_sub c
  have eq : Tagged s b (s.a 21) 0 7 ∧ mass4 s b (s.a 21) 7 = 3 := by
    change 3 ≤ mass4 s b (s.a 21) 7 at min
    by_cases x : Tagged s b (s.a 21) 0 7 <;> simp [mass4,copies,count,x,na,u,c] at min ⊢
  have mem : s.mem 7 := (eq.1.2.resolve_right (fun y => loc.no2p 7 h.1 y.1 (y.2.1 (by decide)))).1
  refine ⟨mem,(c.2.2.1.2.2 (by decide)).symm,eq.2,c,?_⟩
  intro q hq ne
  have cap := Nat.le_of_eq eq.2
  exact ⟨seven_free cov g h.1 star cap hq ne,fun _ => through_free cov loc.clean g h.1 star cap hq ne⟩

def Focus (s : Family) (b : Int) :=
  (∀ z, Row s z → Good s b z) ∧
  (∀ z r, Good s b z → Good s b r → ∀ p, Leaf p →
    Tagged s b z 2 p → Tagged s b r 2 p → z%3 = r%3) ∧
  (∀ z, Good s b z → ∀ p q, Leaf p → Leaf q → Tagged s b z 1 p → Tagged s b z 2 q → p=q) ∧
  ((NoOne fun n => Tagged s b 0 1 n) ∨
    ∃ z, Good s b z ∧ NoOne (Tagged s b z 2) ∧ NoOne (Tagged s b z 3))

theorem focus (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (hb : Parity s b) (no : ¬AtFive s b) : Focus s b := by
  have good (z : Int) (m : Row s z) : Good s b z :=
    ⟨hb,m,fun h => no_active_six triple_repeat cov cl hb h.1 (h.2.1 (by decide))⟩
  have one := fun z r g h p => unique_centre (p := p) cov cl ns no (z := z) (r := r) g h
  have same := fun z g p q => same_prime (p := p) (q := q) cov cl ns (z := z) (b := b) g
  refine ⟨good,one,same,?_⟩
  by_cases none : NoOne (fun n => Tagged s b 0 1 n)
  · exact .inl none
  right
  apply Classical.byContradiction
  intro bad
  have hit (z : Int) (g : Good s b z) : ∃ p, Leaf p ∧ Tagged s b z 2 p := by
    apply Classical.byContradiction
    intro no
    have absent : NoOne (Tagged s b z 2) := fun p hp x => no ⟨p,hp,x⟩
    exact bad ⟨z,g,absent,fun p hp x => absent p hp (tagC_sub x)⟩
  obtain ⟨z,g⟩ := good_exists s hb
  obtain ⟨r,hr,ne⟩ := another_row s z
  obtain ⟨p,hp,x⟩ := hit z g
  obtain ⟨q,hq,y⟩ := hit r (good _ hr)
  apply none
  intro j hj a
  have i := same z g j p hj hp (tagA_row a) x
  have k := same r (good _ hr) j q hj hq (tagA_row a) y
  subst p; subst q
  exact ne (one z r g (good _ hr) j hj x y)

end NDCSGeneral.Q3.Nine
