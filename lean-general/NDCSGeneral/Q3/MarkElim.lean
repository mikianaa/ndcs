import NDCSGeneral.Q3.RowSplit
import NDCSGeneral.Q3.MarkPrice

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Forward
set_option maxHeartbeats 2500000
variable {s : Family} {b r : Int} {N q : Nat} {X : Trials}

theorem marked_sum {a b u v d e f g h q : Nat} (l : 2 ≤ q) (p : 0 < d)
    (he : 1000*e ≤ a*d) (hf : 1000*f ≤ b*d) (hg : 1000*g ≤ u*d) (hh : 1000*h ≤ v*d)
    (cost : 4000+2*b+v+(q-2)*(2*a+u) < 3000*(q-1)) :
    2*(2*f+(2*q-2-2)*e) + (8*d+2*h+(2*q-2-2)*g) < 3*((2*q-2)*d) := by
  rw [show 2*q-2-2 = 2*(q-2) by omega,show 2*q-2 = 2*(q-1) by omega]
  have c := Nat.mul_lt_mul_of_pos_right cost p
  have i := Nat.mul_le_mul_left (q-2) he
  have j := Nat.mul_le_mul_left (q-2) hg
  grind

theorem marked {τ w : Nat → Nat} (hq : Leaf q) (a : Avoid q X)
    (h : Affordable X q) (v : valid front X) (eq : τ q = 2)
    (same : ∀ p ∈ X, τ p = front p) (limit : w q ≤ 5)
    (single : ∀ n, ¬q ∣ n → w n ≤ 4) (paired : ∀ n, ¬q ∣ n → capacity w [q] n ≤ 9) :
    2*envelope τ (fun _ => 1) (q::X) [] + envelope τ w (q::X) [] <
      3*den τ (q::X) := by
  have small {n c : Nat} (u : Small front X n c) : Small τ X n c := by
    obtain ⟨e,g⟩ := envelope_order (v := fun _ => n) (fun _ => Nat.le_refl _) same []
    rw [Small,e]
    exact Nat.le_trans (Nat.mul_le_mul_left _ g) u
  have legal : valid τ X := by
    intro p m
    rw [same _ m]; exact v _ m
  ·
    obtain ⟨i,j,k,l,y,z,t,u,c⟩ := h
    have m := two_levels (τ := τ) (w := fun _ => 1) (lo := fun _ => 1) (hi := fun _ => 2)
      hq a (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
    have o := two_levels (τ := τ) (lo := fun _ => 4) (hi := fun _ => 9) hq a single paired
    rw [eq] at m o
    rw [den,eq]
    have p := Nat.mul_le_mul_right (den τ X) (by omega : 2*w q-2 ≤ 8)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 2 (by simpa using m))
      (Nat.le_trans o (Nat.add_le_add (Nat.add_le_add p (Nat.le_refl _)) (Nat.le_refl _))))
      (marked_sum (by have := hq.1; omega) (den_pos legal) (small y) (small z) (small t) (small u) c)

theorem no_mark (cov : Covers s) (loc : LocalData s b) (pair : Pair s b 5)
    (pivot : mass4 s b (s.a 15) 5 ≤ 2) (hq : Leaf q) (ne : q ≠ 5)
    (slot : Slot s b r 6 q) : False := by
  obtain ⟨M,h⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  have lim : Bound s N := fun i m => Nat.le_trans (h i m) (by unfold N n; omega)
  have m : q ∈ primes 5 N := primes_mem.mpr
    ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  have pr := first n
  rw [pr] at m
  have mem := (List.mem_cons.mp m).resolve_left ne
  let X := (7::11::suffix n).erase q
  have perm : (5::q::X).Perm (primes 5 N) := by
    rw [pr]; exact (List.perm_cons_erase mem).symm.cons 5
  have nd := perm.nodup_iff.mpr (primes_nodup _ _)
  have avoid : Avoid q X := by
    intro p e
    obtain ⟨a,d⟩ := away perm p (List.mem_cons_of_mem q e)
    exact ⟨a,fun k => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (k.symm ▸ e)⟩
  let σ (p : Nat) := if p = q then 2 else front p
  have same : ∀ p ∈ X, σ p = front p := fun p t => if_neg (Ne.symm (avoid p t).2)
  have eq : σ q = 2 := if_pos rfl
  have v : valid front X := fun p t =>
    legal n p (perm.mem_iff.mp (List.mem_cons_of_mem 5 (List.mem_cons_of_mem q t)))
  have vs : valid σ (q::X) := by
    intro p t
    rcases List.mem_cons.mp t with rfl|t
    · rw [eq]; have := hq.1; omega
    rw [same _ t]; exact v _ t
  let A := mass4 s b (s.a 15)
  have first_level : ∀ i, ¬5 ∣ i → A i ≤ 1 := pair_through loc.clean pair
  have pay := five_split (lo := fun _ => 1) (hi := fun i => A (i*5))
    cov (pair_good loc pair) lim perm vs pivot first_level (fun _ _ => Nat.le_refl _)
  let w := fun i => 1 + A (i*5)
  have cap (i : Nat) : w i ≤ 5 := Nat.add_le_add_left (four s b (s.a 15) (i*5)) 1
  have single (i : Nat) (d : ¬q ∣ i) : w i ≤ 4 := by
    have miss := miss_mul hq leaf5 ne d
    have na : ¬Tagged s b (s.a 15) 1 (i*5) := by
      intro t
      apply miss
      apply hq.dvd_of_gcd
      rw [Nat.gcd_comm]
      exact ac loc.clean t.1 t.2.2.1 slot
    have short : A (i*5) ≤ 3 := by
      by_cases e : Tagged s b (s.a 15) 0 (i*5) <;>
        by_cases g : Tagged s b (s.a 15) 2 (i*5) <;>
        by_cases u : Tagged s b (s.a 15) 3 (i*5) <;> simp [A,mass4,copies,count,na,e,g,u]
    exact Nat.add_le_add_left short 1
  have both (i : Nat) (d : ¬q ∣ i) : capacity w [q] i ≤ 9 :=
    Nat.add_le_add (single i d) (cap (i*q))
  exact Nat.not_lt_of_ge pay (marked hq avoid (mark_price n q hq ne mem) v eq same
    (cap q) single both)

end NDCSGeneral.Q3.Nine
