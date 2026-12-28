import NDCSGeneral.Q3.ForwardGrid

namespace NDCSGeneral.Q3.Forward
open Sieve DP Three

variable {q N r : Nat} {s : Family} {b z : Int} {X : Trials}

theorem price_star (cov : Covers s) (good : Good s b z) (lim : Bound s N)
    (perm : (q::X).Perm (primes 5 N)) (v : valid front X) (hq : Leaf q)
    (h : Through s b z q) (hr : 1 ≤ r) (l : r+4 ≤ q) : ¬ceiling X r := by
  have miss := (List.nodup_cons.mp (perm.nodup_iff.mpr (primes_nodup _ _))).1
  have a : Avoid q X := by
    intro p m
    have k := primes_mem.mp (perm.mem_iff.mp (List.mem_cons_of_mem _ m))
    exact ⟨⟨k.2.1,k.2.2.2⟩,by rintro rfl; contradiction⟩
  let σ (p : Nat) := if p = q then 2*q-2*r else front p
  have e : ∀ p ∈ X, σ p = front p := fun p m => if_neg (Ne.symm (a p m).2)
  have x : σ q = 2*q-2*r := if_pos rfl
  have law : valid σ (q::X) := by
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    rw [e p m]
    exact v p m
  have h0 := reordered cov good lim perm σ law
  change den σ (q::X) ≤ envelope σ (mass4 s b z) (q::X) [] at h0
  obtain ⟨eq,y⟩ := envelope_order (v := mass4 s b z) (fun _ => Nat.le_refl _) e []
  have t := (envelope_order (w := fun _ => 5) (paired hq h) e []).2
  rw [←pack] at t
  have k := Nat.le_trans y (miss_price hq h a [] (by simp [Avoid]))
  have bound := four s b z q
  rw [den,envelope,capacity,eq,Nat.sub_eq_zero_of_le
    (by omega : 2*mass4 s b z q ≤ σ q),Nat.zero_mul,Nat.zero_add,
    show 2*q-σ q=2*r by omega] at h0
  have f := Nat.le_trans h0 (Nat.add_le_add (Nat.mul_le_mul_left 2 t)
    (Nat.mul_le_mul_left _ k))
  rw [show 2*r-2=2*(r-1) by omega,Nat.mul_assoc,Nat.mul_assoc,←Nat.mul_add] at f
  exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left f (by decide))

theorem no_large_star (cov : Covers s) (good : Good s b z)
    (hq : Leaf q) (l : 11 ≤ q) : ¬Through s b z q := by
  obtain ⟨M,h⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  have lim : Bound s N := fun i m => Nat.le_trans (h i m) (by unfold N n; omega)
  have m : q ∈ primes 5 N := primes_mem.mpr
    ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  obtain ⟨r,hr,u,g⟩ := upper n hq l m
  intro t
  exact price_star cov good lim (List.perm_cons_erase m).symm
    (fun p a => legal n _ (List.mem_of_mem_erase a)) hq t hr u g

theorem common (cov : Covers s) (cl : Clean s) (ns : NoSix s)
    (good : Good s b z) (hq : Leaf q)
    (ac : Tagged s b z 1 q ∨ Tagged s b z 3 q) (bb : Tagged s b z 2 q) : q < 11 := by
  apply Nat.lt_of_not_ge
  intro l
  apply no_large_star cov good hq l
  intro n d
  have gc : Nat.gcd q n = 1 := Atom.coprime ⟨hq.ordinary.1,hq.2⟩ d
  have a : ¬Tagged s b z 1 n := fun t => tagAC_inter cl ns ac (.inl t) gc
  have b' : ¬Tagged s b z 2 n := fun t => tagB_inter cl ns bb t gc
  have c : ¬Tagged s b z 3 n := fun t => tagAC_inter cl ns ac (.inr t) gc
  by_cases e : Tagged s b z 0 n <;> simp [mass4,copies,count,a,b',c,e]

end NDCSGeneral.Q3.Forward
