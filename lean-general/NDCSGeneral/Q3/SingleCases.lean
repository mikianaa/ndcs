import NDCSGeneral.Q3.SinglePrices
import NDCSGeneral.Q3.SingleSplit

namespace NDCSGeneral.Q3.Ten
open DP Sieve Three Forward Nine
set_option maxHeartbeats 2500000

variable {s : Family} {b r : Int} {p q i c k : Nat} {K : Trials}

theorem levels (hq : Leaf q) (l : 11 ≤ q) :
    q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ 23 ≤ q := by
  have := hq.ordinary.2.2.1
  have := hq.ordinary.2.2.2
  omega

theorem prices (n : Nat) (hq : Leaf q) (l : 11 ≤ q) (m : q ∈ 11::suffix n) :
    ∃ j, 1 ≤ j ∧ j+2 ≤ q ∧
      Price (plan false) (7::((11::suffix n).erase q)) [7] 4 j 2 2 3 4 ∧
      Price (plan false) (5::((11::suffix n).erase q)) [5] 5 j 2 2 2 4 := by
  rcases levels hq l with rfl|rfl|rfl|rfl|e
  · rw [suffix_eq]; exact ⟨9,by decide,by decide,price_5_11 n,price_7_11 n⟩
  · rw [suffix_eq]; exact ⟨11,by decide,by decide,price_5_13 n,price_7_13 n⟩
  · rw [suffix_eq]; exact ⟨15,by decide,by decide,price_5_17 n,price_7_17 n⟩
  · rw [suffix_eq]; exact ⟨17,by decide,by decide,price_5_19 n,price_7_19 n⟩
  exact ⟨21,by decide,e,price_5_23 n q m,price_7_23 n q m⟩

theorem marked_large (cov : Covers s) (good : Good s b r) (hq : Leaf q) (l : 11 ≤ q)
    (cases : Counts (mass4 s b r) 5 q [7] 4 2 2 3 4 ∨
      Counts (mass4 s b r) 7 q [5] 5 2 2 2 4) : False := by
  obtain ⟨M,h⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  have lim : Bound s N := fun i m => Nat.le_trans (h i m) (by unfold N n; omega)
  have m : q ∈ primes 5 N := primes_mem.mpr
    ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  rw [first] at m
  have t := (List.mem_cons.mp ((List.mem_cons.mp m).resolve_left (by omega))).resolve_left (by omega)
  obtain ⟨j,j1,j2,u,v⟩ := prices n hq l t
  let X := (11::suffix n).erase q
  have a : (5::q::7::X).Perm (primes 5 N) := by
    rw [first]
    exact ((List.Perm.swap _ _ _).trans ((List.perm_cons_erase t).symm.cons 7)).cons 5
  have d : (7::q::5::X).Perm (primes 5 N) := by
    rw [first]
    exact (((List.Perm.swap _ _ _).trans ((List.perm_cons_erase t).symm.cons 5)).cons 7).trans
      (List.Perm.swap _ _ _)
  have valid_tail {p : Nat} {Y : Trials} (perm : (p::q::Y).Perm (primes 5 N)) :
      valid (plan false) Y := fun i g => plan_valid false n i
        (perm.mem_iff.mp (List.mem_cons_of_mem p (List.mem_cons_of_mem q g)))
  rcases cases with c|c
  · exact split_price cov good lim a (valid_tail a) leaf5 hq (by omega) (by decide)
      j1 j2 (by decide) c u
  exact split_price cov good lim d (valid_tail d) Cells.leaf_seven hq (by omega) (by decide)
    j1 j2 (by decide) c v

theorem marked_small (cov : Covers s) (good : Good s b r)
    (cases : Counts (mass4 s b r) 5 7 [] 4 1 2 3 4 ∨
      Counts (mass4 s b r) 5 7 [11,13,17,19,23] 4 2 2 3 2) : False := by
  obtain ⟨n,h⟩ := s.finite
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (h i m) (by omega)
  have a : (5::7::11::suffix n).Perm (primes 5 (11+(262133+n))) := by rw [first]
  have v (t : Bool) : valid (plan t) (11::suffix n) := by
    have u := plan_valid t n
    rw [first] at u
    exact valid_cons (valid_cons u)
  rcases cases with c|c
  · have m := price_5_7_met n
    rw [←suffix_eq] at m
    exact split_price cov good lim a (v false) leaf5 Cells.leaf_seven (by decide) (by decide)
      (by decide) (by decide) (by decide) c m
  have m := price_5_7 n
  rw [←suffix_eq] at m
  exact split_price cov good lim a (v true) leaf5 Cells.leaf_seven (by decide) (by decide)
    (by decide) (by decide) (by decide) c m

end NDCSGeneral.Q3.Ten
