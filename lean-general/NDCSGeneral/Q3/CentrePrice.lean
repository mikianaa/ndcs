import NDCSGeneral.Q3.TwoPrices
import NDCSGeneral.Q3.CentreCommon

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Forward
set_option maxHeartbeats 2000000
variable {s : Family} {b z r : Int} {p q N k l : Nat} {X : Trials}

theorem erase_price {a b c : Nat} (h : Budget X a b c)
    (m : p ∈ X) (v : valid front X) : Budget (X.erase p) a b c :=
  ⟨dummy h.1 m v,dummy h.2.1 m v,dummy h.2.2 m v⟩

theorem allow {a b c : Nat} (h : Budget X a b c)
    (k1 : 1 ≤ k) (k2 : k+2 ≤ p) (l1 : 1 ≤ l) (l2 : l+2 ≤ q)
    (e : (k-1)*(b+(l-1)*a)+4000+c+(l-1)*b < 1000*(k*l)) :
    Discounted X p q := ⟨k,l,a,b,c,k1,k2,l1,l2,h.1,h.2.1,h.2.2,e⟩

theorem tiers (hp : Leaf p) : p=5 ∨ p=7 ∨ p=11 ∨ 13 ≤ p := by
  have := hp.1
  have := hp.ordinary.2.2.1
  have := hp.ordinary.2.2.2
  omega

theorem distinct_price (n : Nat) (hp : Leaf p) (hq : Leaf q) (ord : p < q)
    (m : p ∈ 5::7::11::suffix n) (u : q ∈ (5::7::11::suffix n).erase p) :
    Discounted (((5::7::11::suffix n).erase p).erase q) p q := by
  have v := legal n
  rw [first] at v
  have v' : valid front ((5::7::11::suffix n).erase p) :=
    fun _ t => v _ (List.mem_of_mem_erase t)
  rcases tiers hp with rfl|rfl|rfl|e
  · rcases tiers hq with rfl|rfl|rfl|g
    · omega
    · exact allow (k := 3) (l := 5) (price11 n) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact allow (k := 3) (l := 9) (price7 n) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    exact allow (k := 3) (l := 11) (erase_price (price7_11 n) u v') (by decide) (by decide)
      (by decide) g (by decide)
  · rcases tiers hq with rfl|rfl|rfl|g
    · omega
    · omega
    · exact allow (k := 5) (l := 9) (price5 n) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    exact allow (k := 5) (l := 11) (erase_price (price5_11 n).1 u v') (by decide) (by decide)
      (by decide) g (by decide)
  · have g : 13 ≤ q := by have := tiers hq; omega
    exact allow (k := 9) (l := 11) (erase_price (price5_7 n) u v') (by decide) (by decide)
      (by decide) g (by decide)
  exact allow (k := 11) (l := 11) (erase_price (erase_price (price5_7_11 n) m v) u v')
    (by decide) e (by decide) (by omega) (by decide)

theorem sorted_pair (cov : Covers s) (good : Good s b z) (hp : Leaf p) (hq : Leaf q)
    (ord : p < q) (h : Caps (mass4 s b z) p q) : False := by
  obtain ⟨M,hm⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  let Y := primes 5 N
  have lim : Bound s N := fun i m => Nat.le_trans (hm i m) (by unfold N n; omega)
  have m : p ∈ Y := primes_mem.mpr ⟨by unfold N n; omega,hp.1,hp.ordinary.1,hp.2⟩
  have u : q ∈ Y := primes_mem.mpr ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  have i := List.perm_cons_erase m
  have j := (List.mem_cons.mp (i.mem_iff.mp u)).resolve_left (by omega)
  have perm := ((List.perm_cons_erase j).symm.cons p).trans i.symm
  apply exclude_two cov good lim perm _ hp hq (by omega) h
  · have e : Y = 5::7::11::suffix n := first n
    rw [e] at m j ⊢
    exact distinct_price n hp hq ord m j
  exact fun _ t => legal n _ (List.mem_of_mem_erase (List.mem_of_mem_erase t))

theorem same_prime (cov : Covers s) (cl : Clean s) (ns : NoSix s) (good : Good s b z)
    (hp : Leaf p) (hq : Leaf q) (ha : Tagged s b z 1 p) (hb : Tagged s b z 2 q) : p=q := by
  by_cases e : p=q
  · exact e
  have h := two_caps cl ns hp hq e ha hb
  rcases Nat.lt_or_gt_of_ne e with lt|gt
  · exact False.elim (sorted_pair cov good hp hq lt h)
  exact False.elim (sorted_pair cov good hq hp gt (caps_swap h))

noncomputable def added (s : Family) (b z : Int) (n : Nat) := 1 + mass4 s b z (n*7)
noncomputable def skip (n : Nat) := 5::11::suffix n

theorem seven_low (n : Nat) (cov : Covers s) (good : Good s b z) (hp : Leaf 7)
    (lim : Bound s (11+(262133+n))) (h : Through s b z 7) (one : 1 ≤ k)
    (pivot : mass4 s b z 7 + k ≤ 7) :
    k*den front (skip n) ≤ (k-1)*envelope front (fun _ => 1) (skip n) [] +
      envelope front (added s b z) (skip n) [] := by
  have v := legal n
  rw [first] at v
  have d : (7::skip n).Perm (primes 5 (11+(262133+n))) := by rw [first]; exact .swap _ _ _
  exact peel cov good lim d (fun _ t => v _ (by
    rw [←first]; exact d.mem_iff.mp (List.mem_cons_of_mem 7 t))) hp one pivot h
    (fun i m => Nat.add_le_add (h i m) (Nat.le_refl _))

theorem seven_three (cov : Covers s) (good : Good s b z) (hp : Leaf 7)
    (h : Through s b z 7) : 3 ≤ mass4 s b z 7 := by
  obtain ⟨n,hm⟩ := s.finite
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (hm i m) (by omega)
  apply Nat.le_of_not_gt
  intro l
  have pay := seven_low (k := 5) n cov good hp lim h (by decide) (by omega)
  have u := (envelope_order (X := skip n) (v := added s b z) (w := fun _ => 5)
    (σ := front) (τ := front) (fun i => Nat.add_le_add_left (four s b z (i*7)) 1)
    (fun _ _ => rfl) []).2
  obtain ⟨⟨a,_,_⟩,c⟩ := price5_11 n
  change Small front (skip n) 1 32 at a
  change Small front (skip n) 5 4372 at c
  unfold Small at a c
  have v := legal n
  rw [first] at v
  have d : valid front (skip n) := by
    intro i m
    apply v
    simp only [skip,List.mem_cons] at m ⊢
    grind
  have := den_pos d
  omega

end NDCSGeneral.Q3.Nine
