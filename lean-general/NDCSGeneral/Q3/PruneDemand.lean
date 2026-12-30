import NDCSGeneral.Q3.PruneSeven

namespace NDCSGeneral.Q3.Pure
open DP Three Sieve Grid Cells Twenty

variable {s : Family} {b r c : Int} {i : Cell} {M : Nat} {w : Nat → Nat}

theorem pruned_row (cov : Covers s) (cl : Clean s) (hb : Parity s b)
    (h : AtFive s b) (sur : Survives s b r c) (lim : Bound s M)
    {w : Nat → Nat} (cap : ∀ n, copies cellTags (uniqueUse s b r c) n ≤ w n)
    {a : Nat} (ha : 1 ≤ a) (hi : a ≤ 7)
    (loss : copies cellTags (uniqueUse s b r c) 7 + a ≤ 7) : rowDemand a w M := by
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
  have bounded : Bound s (7+n) := fun d hd => Nat.le_trans (lim d hd) le
  have z := cover_price _ _ _ _ (primes_nodup _ _) vσ (prune_grid cov cl hb h bounded sur)
  have low : den σ (primes 7 (7+n)) ≤ envelope σ (copies cellTags (uniqueUse s b r c))
      (primes 7 (7+n)) [] := by
    apply Nat.le_trans z
    apply price_envelope σ _ (by simp) (primes_nodup _ _)
    · rintro ⟨j,d⟩ hi' hu
      have ho : Outside d := hu.1.1
      exact ⟨hu,ho.1.2.1,fun _ hp hd => .inr (row5_support (entries_mem.mp hi').2 ho hp hd)⟩
    simpa using (show ∀ p ∈ primes 7 (7+n), Atom p from fun _ m => (primes_mem.mp m).2.2)
  obtain ⟨d,u⟩ := envelope_order cap eq [7]
  have l := (envelope_order cap eq []).2
  rw [seven_grid,den,envelope,capacity,d,show σ 7 = 14-2*a by simp [σ],
    Nat.sub_eq_zero_of_le (by omega : 2*copies cellTags (uniqueUse s b r c) 7 ≤ 14-2*a),
    Nat.zero_mul,Nat.zero_add,show 2*7-(14-2*a) = 2*a by omega,
    show 2*a-2 = 2*(a-1) by omega] at low
  rw [Nat.mul_assoc,Nat.mul_assoc 2 (a-1),←Nat.mul_add] at low
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left low (by decide))
    (Nat.add_le_add u (Nat.mul_le_mul_left _ l))

theorem need_pruned (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b)
    (sur : Survives s b i.row i.col) (lim : Bound s M)
    (cap : ∀ u, copies cellTags (uniqueUse s b i.row i.col) u ≤ w u)
    (small : ∀ u, w u ≤ 5) {r : Nat} (hr : 2 ≤ r)
    (loss : copies cellTags (uniqueUse s b i.row i.col) 7 + r ≤ 7) : Need r w M := by
  unfold Need
  intro m v n le τ ok
  have hv : v < m := by have := small 11; have := small 77; unfold v m; omega
  let F := cleanCell s b i.row i.col
  let L := entries cellTags (11+n)
  have cnt (u) : Sieve.count L (fun j => F j ∧ j.2 = u) ≤ w u :=
    Nat.le_trans (fixed_count (N := 11+n) (U := uniqueUse s b i.row i.col) (tags := cellTags) u) (cap u)
  obtain ⟨A,B,g⟩ := retain (F := F) (L := L) (r := r) (m := m) (v := v) (digits s) (by omega) hv
    (Nat.le_trans (Nat.add_le_add_right (fixed_count (N := 11+n) (U := uniqueUse s b i.row i.col) (tags := cellTags) 7) r) loss)
    (by apply Nat.le_trans (Nat.add_le_add_right (cnt 11) m); have := small 11; unfold m; omega) (cnt 77)
  have bound : Bound s (11+n) := fun j hj => Nat.le_trans (lim j hj) le
  exact variants_grid (V := uniqueUse s b i.row i.col) hr hv g
    (prune_grid cov cl hb h bound sur) (fun _ _ f => f.1.1) cap ok


theorem prune_both {P : Board} {F G : Choice} (cov : Covers s) (cl : Clean s)
    (h : SixCore s b) (ne : s.a 15%3 ≠ s.a 30%3) (lim : Bound s M)
    (live : Valid s b P) (hf : Allowed false F) (hg : Allowed false G)
    (pd : Padded s b P F G) : Demand (fresh s b P) F G M ∧ AllNeed (fresh s b P) F G M := by
  have empty := split_empty cl h ne live
  have cell {x : Cell} (hi : x ∈ [P.a,P.b,P.c,P.d]) (e : Coord) (mem : e ∈ [Vec.a,Vec.b,Vec.c,Vec.d])
      (cap : ∀ n, plain s b x n ≤ midway F G e n) :
      rowDemand (freshSize s b x) (midway F G e) M ∧ Need (freshSize s b x) (midway F G e) M := by
    have cost (n) : copies cellTags (uniqueUse s b x.row x.col) n ≤ midway F G e n := by
      apply Nat.le_trans _ (cap n)
      have a := single_use s b x.row x.col n
      rw [profile,empty x hi,Nat.add_zero] at a
      exact Nat.le_trans (count_mono fun _ u => u.1) a
    have small (n) : midway F G e n ≤ 5 := by
      have k := (tiny e mem (hf n) (hg n)).2
      rw [mid_coord e mem] at k
      exact k
    obtain ⟨l,g,v⟩ := fresh_loss (i := x) (split_no_row cl h ne (live x hi).1)
    exact ⟨pruned_row cov cl h.2.2.1 h.2.2.2.1 (live x hi) lim cost (by omega) (by omega) v,
      need_pruned (i := x) cov cl h.2.2.1 h.2.2.2.1 (live x hi) lim cost small l v⟩
  have a := cell (x := P.a) (by simp) Vec.a (by simp) (fun n => (pd n).1)
  have b' := cell (x := P.b) (by simp) Vec.b (by simp) (fun n => (pd n).2.1)
  have c := cell (x := P.c) (by simp) Vec.c (by simp) (fun n => (pd n).2.2.1)
  have d := cell (x := P.d) (by simp) Vec.d (by simp) (fun n => (pd n).2.2.2)
  exact ⟨⟨a.1,b'.1,c.1,d.1⟩,a.2,b'.2,c.2,d.2⟩

end NDCSGeneral.Q3.Pure
