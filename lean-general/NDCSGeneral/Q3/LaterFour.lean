import NDCSGeneral.Q3.EarlyFour

namespace NDCSGeneral.Q3.DP
open Three Sieve

variable {p q a b : Nat} {U : Slots} {t : Bool} {S X Y : List Nat}

theorem large_flat (n : Nat) (h : 4 ≤ n) : 2*(2+n) ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=3
    · subst n; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem late_flat (hp : 4096 < p) (j : Nat) {c : Nat} (h : 2*c ≤ 5*2^j) :
    2*c-duo p ≤ base duo p j := by
  unfold base
  by_cases small : j < 4
  · have d : 40 ≤ duo p := by
      rw [duo,if_neg (by omega : ¬p≤4096)]
      unfold sched
      by_cases e : p ≤ 262144
      · rw [if_pos e]
        simp only [if_neg (by omega : ¬p<5),if_neg (by omega : ¬p<11),
          if_neg (by omega : ¬p<23),if_neg (by omega : ¬p<53),if_neg (by omega : ¬p<97),
          if_neg (by omega : ¬p<191),if_neg (by omega : ¬p<367),
          if_neg (by omega : ¬p<691),if_neg (by omega : ¬p<1301),if_neg (by omega : ¬p<2399)]
        split <;> (try split) <;> omega
      rw [if_neg e]; split <;> omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 3)
    omega
  have := large_flat j (by omega)
  omega

theorem half_bound (ha : Leaf a) (hp : Leaf p) (ne : a ≠ p)
    (must : ∀ n, triple U n → a ∣ n) (ns : S.Nodup) (pr : ∀ r ∈ S, Leaf r) :
    2*capacity (copies [1,3,6] U) S p ≤ 5*2^S.length := by
  have z := compulsory_capacity (D := [a]) (by simp) (by simpa using ha) (U := U)
    (by simpa using must) ns pr p
  by_cases m : a ∈ S <;> simp [odds,at_pivot ha hp ne,m] at z <;> omega

theorem later_bill (req : Required U t a b q) (nd : X.Nodup)
    (pr : ∀ r ∈ X, Leaf r) (hi : ∀ r ∈ X, 4096 < r)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) (dis : ∀ r ∈ X, r ∉ S) :
    envelope duo (copies [1,3,6] U) X S ≤ bill duo (byCount (base duo)) X S := by
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have go (T : List Nat) := ih (S := T) nd (fun r m => pr r (List.mem_cons_of_mem _ m))
      (fun r m => hi r (List.mem_cons_of_mem _ m))
    have rest := fun r m => dis r (List.mem_cons_of_mem p (l := X) m)
    have cap : 2*capacity (copies [1,3,6] U) S p ≤ 5*2^S.length := by
      by_cases e : a=p
      · subst p
        exact half_bound req.hq hp (Nat.ne_of_gt req.aq) req.top ns ps
      exact half_bound req.ha hp e req.first ns ps
    rw [envelope,Nat.add_assoc,bill]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (late_flat (hi p (by simp)) _ cap))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (go _ ?_ ?_ ?_))
        (Nat.mul_le_mul_left _ (go _ ns ps rest)))
    · exact List.nodup_cons.mpr ⟨dis p (by simp),ns⟩
    · simp [hp]; exact ps
    intro r e
    simp only [List.mem_cons]
    exact fun g => (rest r e) (g.resolve_left (by rintro rfl; contradiction))

theorem later_run (hi : ∀ r ∈ X, 4096 < r) (s : State) :
    run duo (base duo) lastBin 3 X s = compute X s := by
  unfold compute
  induction X generalizing s with
  | nil => rfl
  | cons p X ih =>
    have eq : duo p = sched p := if_neg (Nat.not_le_of_gt (hi p (by simp)))
    have f : base duo p = base sched p := by funext j; simp [base,eq]
    simp only [run,ih (fun r e => hi r (List.mem_cons_of_mem _ e)),f,eq]

theorem suffix_run :
    run duo (base duo) lastBin 3 (strip 4096 258048) s1 = (z64-z1,s64) := by
  rw [later_run (fun _ h => (strip_mem.mp h).1)]
  have pre : primes 5 4096 = segment 0 4096 := by
    have z := primes_strip 0 4096
    rw [strip_segment (by decide),show primes 5 0 = [] by simp [primes,List.range_succ],
      List.nil_append] at z
    exact z
  have h : compute (segment 0 4096) s0 = (z1,s1) := chunk0.1
  have t := prefix_total
  rw [show primes 5 262144 = _ from primes_strip 4096 258048,pre,
      show start weight lastBin = s0 by rfl] at t
  unfold compute at h t ⊢
  rw [run_join,h] at t
  dsimp only at t
  obtain ⟨a,b⟩ := Prod.mk.inj t
  exact Prod.ext (by change _ = z64-z1; omega) b

theorem collect_stage {τ v : Nat → Nat} {W u z : Nat}
    (h : W*envelope τ v X [] ≤ den τ X*u)
    (k : W*mass τ X.reverse (envelope τ v Y) ≤ den τ X*den τ Y*z) :
    W*envelope τ v (X++Y) [] ≤ den τ (X++Y)*(u+z) := by
  have e := DP.split (τ := τ) (w := v) X Y []
  rw [mass,mass,List.append_nil] at e
  rw [e,den_append,Nat.mul_add,Nat.mul_add (den τ X * _),Nat.mul_left_comm W]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))) k

theorem duo_prefix (req : Required U t a b q) :
    let X := primes 5 262144
    scale4*envelope duo (copies [1,3,6] U) X [] ≤ den duo X*(tariff t+(z64-z1)) ∧
    Bounds duo X.reverse scale4 lastBin s64 := by
  obtain ⟨h,c⟩ := early_four req
  have pr : ∀ r ∈ strip 4096 258048, Leaf r :=
    fun _ e => ⟨(strip_mem.mp e).2.2.1,(strip_mem.mp e).2.2.2.2⟩
  have v := duo_valid pr
  have z := prefix_bound (g := base duo) (c := 3) c v (fun p _ j _ => base_cap p j)
  rw [suffix_run] at z
  have e := primes_strip 4096 258048
  change primes 5 262144 = _ at e
  dsimp only
  rw [e,List.reverse_append]
  refine ⟨collect_stage h ?_,z.2⟩
  dsimp only at z
  rw [den_reverse] at z
  apply Nat.le_trans _ z.1
  apply Nat.mul_le_mul_left
  apply mono
  intro S hs
  have f : ∀ r ∈ S, r ∈ primes 5 4096 := fun _ m => List.mem_reverse.mp (hs.subset m)
  apply later_bill req (strip_nd ..) pr (fun _ m => (strip_mem.mp m).1)
    (hs.nodup ((List.reverse_perm _).nodup_iff.mpr (primes_nodup 5 4096))) (fun _ m => leaf_primes _ _ (f _ m))
  intro r m n
  exact Nat.not_le_of_gt (strip_mem.mp m).1 (primes_mem.mp (f r n)).1

end NDCSGeneral.Q3.DP
