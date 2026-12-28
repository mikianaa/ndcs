import NDCSGeneral.Q3.FiveRows

namespace NDCSGeneral.Q3.Three
open Sieve DP Classical

variable {U : Slots} {f : Digits} {c d : Int} {M N a : Nat} {τ w v : Nat → Nat}

theorem seven_grid (n : Nat) : primes 7 (7+n) = 7 :: strip 7 n := by
  have small : primes 7 7 = [7] := by
    have e : Atom 7 := (primes_mem.mp (show 7 ∈ primes 5 7 by rw [tiny]; simp)).2.2
    simp [primes,List.range_succ,e]
  have e : primes 7 (7+n) = primes 7 7 ++ strip 7 n := by
    unfold primes strip
    rw [List.range_eq_range',List.range_eq_range',show 7+n+1=7+1+n by omega,
      ←List.range'_append_1,List.filter_append,Nat.zero_add]
    congr 1
    apply List.filter_congr
    intro r hr
    have := List.mem_range'.mp hr
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact and_congr_left' (by omega)
  rw [e,small,List.singleton_append]

theorem row5_support {n : Nat} (le : n ≤ N) (ho : Outside n) {p : Nat}
    (hp : Atom p) (hd : p ∣ n) : p ∈ primes 7 N := by
  have ge := (hp.leaf ho.1 hd).1
  have h5 : p ≠ 5 := by rintro rfl; exact ho.2 hd
  have h6 : p ≠ 6 := by rintro rfl; exact ho.1.2.2.1 (Nat.dvd_trans (by decide) hd)
  exact primes_mem.mpr ⟨Nat.le_trans (Nat.le_of_dvd (by have := ho.1.1; omega) hd) le,
    by omega,hp⟩

theorem row5_lower (cov : Bounded5 M U f) (lc : live5 f c) (le : M ≤ N)
    (hv : valid τ (primes 7 N)) :
    den τ (primes 7 N) ≤ envelope τ (copies tags5 (row5 U f c)) (primes 7 N) [] := by
  let F := fun i : Nat × Nat => row5 U f c i.1 i.2
  apply Nat.le_trans (m := price (entries tags5 N) requires τ (primes 7 N) F)
  · apply Sieve.cover_price _ _ _ (fun i => residue (digit5 f i.1 i.2)) (primes_nodup 7 N) hv
    apply project_grid (d := Prod.snd) (a := fun i => digit5 f i.1 i.2)
    · intro y
      obtain ⟨k,n,hk,hn,h,e⟩ := row5_cover cov lc y
      exact ⟨(k,n),entries_mem.mpr ⟨hk,Nat.le_trans hn le⟩,h,e⟩
    rintro ⟨k,n⟩ hi h
    have ho : Outside n := row5_out h
    obtain ⟨p,hp,hd⟩ := atom_factor ho.1.1
    exact ⟨p,row5_support (entries_mem.mp hi).2 ho hp hd,hd⟩
  apply price_envelope τ _ (by simp) (primes_nodup _ _)
  · rintro ⟨k,n⟩ hi h
    have ho : Outside n := row5_out h
    exact ⟨h,ho.1.2.1,fun _ hp hd => .inr (row5_support (entries_mem.mp hi).2 ho hp hd)⟩
  simpa using (show ∀ p ∈ primes 7 N, Atom p from fun _ h => (primes_mem.mp h).2.2)

theorem capacity_order (h : ∀ n, v n ≤ w n) (S : List Nat) (p : Nat) :
    capacity v S p ≤ capacity w S p := by
  induction S generalizing p with
  | nil => exact h p
  | cons r S ih => exact Nat.add_le_add (ih _) (ih _)

theorem envelope_order {σ : Nat → Nat} {X : List Nat} (h : ∀ n, v n ≤ w n)
    (same : ∀ p ∈ X, σ p = τ p) (S : List Nat) :
    den σ X = den τ X ∧ envelope σ v X S ≤ envelope τ w X S := by
  induction X generalizing S with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p X ih =>
    specialize ih (fun r m => same r (List.mem_cons_of_mem _ m))
    rw [den,den,envelope,envelope,same p (by simp),(ih S).1]
    exact ⟨rfl,Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (capacity_order h S p)) _))
      (Nat.mul_le_mul_left _ (ih _).2)) (Nat.mul_le_mul_left _ (ih _).2)⟩

def firstRow (x : Nat → Nat) (n : Nat) := 1+x n
def secondRow (x : Nat → Nat) (n : Nat) := 1+(3-x n)

def rowDemand (a : Nat) (w : Nat → Nat) (M : Nat) :=
  ∀ n, M ≤ 7+n → ∀ τ, valid τ (strip 7 n) →
    a*den τ (strip 7 n) ≤ envelope τ w (strip 7 n) [7] +
      (a-1)*envelope τ w (strip 7 n) []

/-- At seven take doubled threshold 14-2a. The initial hinge vanishes and
the two branches have weights one and a-1 after division by two. -/
theorem retained_row (cov : Bounded5 M U f) (lc : live5 f c)
    (cap : ∀ n, copies tags5 (row5 U f c) n ≤ w n)
    (ha : 1 ≤ a) (hi : a ≤ 7) (loss : copies tags5 (row5 U f c) 7 + a ≤ 7) :
    rowDemand a w M := by
  intro n le τ hv
  let σ := fun p => if p=7 then 14-2*a else τ p
  have eq : ∀ p ∈ strip 7 n, σ p = τ p := fun p m =>
    if_neg (Nat.ne_of_gt (strip_mem.mp m).1)
  have vσ : valid σ (primes 7 (7+n)) := by
    rw [seven_grid]
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · simp [σ]; omega
    rw [eq p m]; exact hv p m
  have z := row5_lower cov lc le vσ
  obtain ⟨d,u⟩ := envelope_order cap eq [7]
  have l := (envelope_order cap eq []).2
  rw [seven_grid,den,envelope,capacity,d,show σ 7 = 14-2*a by simp [σ],
    Nat.sub_eq_zero_of_le (by omega : 2*copies tags5 (row5 U f c) 7 ≤ 14-2*a),
    Nat.zero_mul,Nat.zero_add,show 2*7-(14-2*a) = 2*a by omega,
    show 2*a-2 = 2*(a-1) by omega] at z
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (a-1),←Nat.mul_add] at z
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left z (by decide))
    (Nat.add_le_add u (Nat.mul_le_mul_left _ l))

end NDCSGeneral.Q3.Three
