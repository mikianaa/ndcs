import NDCSGeneral.Q3.SixMarks
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {s : Family} {b r : Int} {M : Trials} {p q n : Nat}

def meets (s : Family) (b : Int) (M : Trials) :=
  ∀ i, clear M i → ¬Tagged s b (s.a 21) 1 (i*7)

def strong (M : Trials) :=
  ¬weak (frontMarks M) ∧
  ((∀ p ∈ M, p ∈ earlyPrimes) → 4 ≤ (frontMarks M).length)

theorem peel_order (n : Nat) :
    (7::(earlyPrimes++tailList n)).Perm (primes 5 (11+(262133+n))) := by
  rw [first,suffix_eq]
  exact .swap _ _ _

theorem peel_legal (n : Nat) :
    atomsOnly (earlyPrimes++tailList n) ∧ valid trial (earlyPrimes++tailList n) := by
  have m (p : Nat) (v : p ∈ earlyPrimes++tailList n) :=
    (peel_order n).mem_iff.mp (List.mem_cons_of_mem _ v)
  refine ⟨?_,fun _ v => plan_valid true n _ (m _ v)⟩
  intro p v
  have z := primes_mem.mp (m p v)
  exact ⟨z.2.1,z.2.2.2⟩

theorem only_early (n : Nat) (e : ∀ p ∈ M, p ∈ earlyPrimes) : outside M (tailList n) := by
  intro p m h
  have l := e p h
  have t : 23 < p := by
    rcases List.mem_append.mp m with a|a <;> have := (strip_mem.mp a).1 <;> omega
  simp [earlyPrimes] at l
  omega

theorem needed7 (loc : LocalData s b) (pair : Pair s b 7) (cov : Covers s)
    (a : atomsOnly M) (hit : meets s b M) (closed : Bool)
    (d : closed → ∀ p ∈ M, p ∈ earlyPrimes) :
    4000 ≤ estimate (frontMarks M) closed := by
  obtain ⟨n,h⟩ := s.finite
  obtain ⟨atoms,v⟩ := peel_legal n
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (h i m) (by omega)
  have star := pair_through loc.clean pair
  have pivot := (restrict_seven cov loc pair).2.2.1
  have pay := peel (lo := fun _ => 1) (hi := added s b (s.a 21)) (k := 4)
    cov (pair_good loc pair) lim (peel_order n) v pair.1 (by decide)
    (by change mass4 s b (s.a 21) 7 + 4 ≤ 7; omega) star
    (fun i m => Nat.add_le_add (star i m) (Nat.le_refl _))
  have small (i : Nat) (hi : clear M i) : added s b (s.a 21) i + 1 ≤ 5 := by
    have na := hit i hi
    by_cases x : Tagged s b (s.a 21) 0 (i*7) <;>
      by_cases y : Tagged s b (s.a 21) 2 (i*7) <;>
      by_cases z : Tagged s b (s.a 21) 3 (i*7) <;> simp [added,mass4,copies,count,na,x,y,z]
  have low := rate_ok (M := []) (w := fun _ => 1) (c := 1) (l := 0) (closed := false)
    (by simp [atomsOnly]) atoms v (by simp) (by decide) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl 1)
  have high := rate_ok (w := added s b (s.a 21)) (l := 1) (c := 5) (closed := closed) a atoms v
    (fun z => only_early n (d z)) (by decide)
    (fun i => Nat.add_le_add_left (four s b (s.a 21) (i*7)) 1) small
  rw [front_rate M _ (fun _ m => m)] at high
  apply Nat.le_of_mul_le_mul_right _ (den_pos v)
  rw [estimate,Nat.add_mul,Nat.mul_assoc 3]
  omega

theorem forced_hits (loc : LocalData s b) (pair : Pair s b 7) (cov : Covers s)
    (a : atomsOnly M) (hit : meets s b M) : strong M := by
  obtain ⟨lo,hi⟩ := pass_marks M
  refine ⟨fun w => Nat.not_lt_of_ge (needed7 loc pair cov a hit false (by simp)) (lo w),?_⟩
  intro e
  have l := needed7 loc pair cov a hit true (fun _ => e)
  omega

noncomputable def support (n : Nat) := (primes 5 n).filter (fun p => decide (p ∣ n))

theorem supported : p ∈ support n ↔ p ≤ n ∧ Leaf p ∧ p ∣ n := by
  rw [support,List.mem_filter,primes_mem,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,⟨h.1.2.1,h.1.2.2.2⟩,h.2⟩,fun ⟨x,y,z⟩ =>
    ⟨⟨x,y.1,y.ordinary.1,y.2⟩,z⟩⟩

theorem meets_cross (cl : Clean s) (o : Ordinary n) (c : Slot s b r 6 n)
    (off : ¬7 ∣ n) : meets s b (support n) := by
  intro i hi h
  have g : Nat.gcd (i*7) n ≠ 1 := ac cl h.1 h.2.2.1 c
  have pos := Nat.gcd_pos_of_pos_right (i*7) (Nat.lt_trans Nat.zero_lt_one o.1)
  obtain ⟨p,hp,d⟩ := atom_factor (show 1 < Nat.gcd (i*7) n by omega)
  have a := Nat.dvd_trans d (Nat.gcd_dvd_right ..)
  have b := Nat.dvd_trans d (Nat.gcd_dvd_left ..)
  have u := hp.leaf o a
  have m : p ∈ support n :=
    supported.mpr ⟨Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one o.1) a,u,a⟩
  exact miss_mul u Cells.leaf_seven (by rintro rfl; contradiction) (hi _ m) b

end NDCSGeneral.Q3.Eleven
