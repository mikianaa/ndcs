import NDCSGeneral.Q3.SevenPrices

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Forward
set_option maxHeartbeats 2500000
variable {s : Family} {b r : Int} {N q : Nat} {X : Trials}

theorem marked7_sum {a b u v d e f g h q : Nat} (l : 2 ≤ q) (p : 0 < d)
    (he : 1000*e ≤ a*d) (hf : 1000*f ≤ b*d) (hg : 1000*g ≤ u*d) (hh : 1000*h ≤ v*d)
    (cost : 4000+3*b+v+(q-2)*(3*a+u) < 4000*(q-1)) :
    3*(2*f+(2*q-2-2)*e) + (8*d+2*h+(2*q-2-2)*g) < 4*((2*q-2)*d) := by
  rw [show 2*q-2-2 = 2*(q-2) by omega,show 2*q-2 = 2*(q-1) by omega]
  have c := Nat.mul_lt_mul_of_pos_right cost p
  have i := Nat.mul_le_mul_left (q-2) he
  have j := Nat.mul_le_mul_left (q-2) hg
  grind

theorem marked7 {τ w : Nat → Nat} (hq : Leaf q) (a : Avoid q X)
    (h : FourDigits X q) (v : valid front X) (eq : τ q = 2)
    (same : ∀ p ∈ X, τ p = front p) (limit : w q ≤ 5)
    (single : ∀ n, ¬q ∣ n → w n ≤ 4) (paired : ∀ n, ¬q ∣ n → capacity w [q] n ≤ 9) :
    3*envelope τ (fun _ => 1) (q::X) [] + envelope τ w (q::X) [] <
      4*den τ (q::X) := by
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
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left 3 (by simpa using m))
      (Nat.le_trans o (Nat.add_le_add (Nat.add_le_add p (Nat.le_refl _)) (Nat.le_refl _))))
      (marked7_sum (by have := hq.1; omega) (den_pos legal) (small y) (small z) (small t) (small u) c)

theorem seven_free (cov : Covers s) (good : Good s b r) (hp : Leaf 7)
    (star : Through s b r 7) (pivot : mass4 s b r 7 ≤ 3)
    (hq : Leaf q) (ne : q ≠ 7) : ∃ i, ¬q ∣ i ∧ Tagged s b r 1 (i*7) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨M,h⟩ := s.finite
  let n := M+q
  let N := 11+(262133+n)
  have lim : Bound s N := fun i m => Nat.le_trans (h i m) (by unfold N n; omega)
  have m : q ∈ primes 5 N := primes_mem.mpr
    ⟨by unfold N n; omega,hq.1,hq.ordinary.1,hq.2⟩
  have pr : (7::skip n).Perm (primes 5 N) := by rw [first]; exact .swap _ _ _
  have mem := (List.mem_cons.mp (pr.mem_iff.mpr m)).resolve_left ne
  let X := (skip n).erase q
  have perm : (7::q::X).Perm (primes 5 N) := ((List.perm_cons_erase mem).symm.cons 7).trans pr
  have avoid := avoid_rest perm
  let σ (p : Nat) := if p = q then 2 else front p
  have same : ∀ p ∈ X, σ p = front p := fun p t => if_neg (Ne.symm (avoid p t).2)
  have eq : σ q = 2 := if_pos rfl
  have v : valid front X := fun p t =>
    legal n p (perm.mem_iff.mp (List.mem_cons_of_mem 7 (List.mem_cons_of_mem q t)))
  have vs : valid σ (q::X) := by
    intro p t
    rcases List.mem_cons.mp t with rfl|t
    · rw [eq]; have := hq.1; omega
    rw [same _ t]; exact v _ t
  let A := mass4 s b r
  let w := fun i => 1 + A (i*7)
  have pay := peel (lo := fun _ => 1) (hi := w) (k := 4)
    cov good lim perm vs hp (by decide) (by omega) star
    (fun i m => Nat.add_le_add (star i m) (Nat.le_refl _))
  have cap (i : Nat) : w i ≤ 5 := Nat.add_le_add_left (four s b r (i*7)) 1
  have single (i : Nat) (d : ¬q ∣ i) : w i ≤ 4 := by
    have na : ¬Tagged s b r 1 (i*7) := fun h => no ⟨i,d,h⟩
    have short : A (i*7) ≤ 3 := by
      by_cases e : Tagged s b r 0 (i*7) <;>
        by_cases g : Tagged s b r 2 (i*7) <;>
        by_cases u : Tagged s b r 3 (i*7) <;> simp [A,mass4,copies,count,na,e,g,u]
    exact Nat.add_le_add_left short 1
  have both (i : Nat) (d : ¬q ∣ i) : capacity w [q] i ≤ 9 :=
    Nat.add_le_add (single i d) (cap (i*q))
  exact Nat.not_lt_of_ge pay (marked7 hq avoid (four_price n q hq ne mem) v eq same
    (cap q) single both)

end NDCSGeneral.Q3.Nine
