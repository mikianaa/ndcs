import NDCSGeneral.Q3.ExtraFloor

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells Classical

variable {u : Kind} {D P S : Trials} {w : Nat → Nat} {p : Nat} {s : State}

theorem fee_cap (u : Kind) (i p j : Nat) :
    bumpFee u i p j ≤ 2*u.add*2^j := by
  unfold bumpFee
  split
  · exact Nat.zero_le _
  rw [Nat.mul_assoc 2 u.add]; unfold delta; omega

theorem pay_mask (md : D.Nodup) (pr : ∀ q ∈ D, Prime q) (req : Forces w D)
    (cap : ∀ n, w n ≤ u.add) (nd : P.Nodup) (ps : ∀ q ∈ P, Prime q)
    (hp : Prime p) (np : p ∉ D) (lt : ∀ q ∈ P, q < p)
    (l : 1 ≤ D.length) (k : D.length ≤ 3) (st : Bounds plan P weight lastBin s) :
    floorD D.length * (weight * mass plan P (increase u w p)) ≤
      den plan P * (2*p-plan p) * (if D ⊆ P then chargeFee u D.length p s else 0) := by
  have h : mass plan P (increase u w p) ≤ mass plan P (gate D (masked u (plan p) D.length)) := by
    apply mono
    intro S hs
    exact via_gate md (fun q m => (pr q m).1) req cap (hs.nodup nd)
      (fun q m => (ps _ (hs.subset m)).1) hp.1 np
  split
  · next sub =>
      have v : valid plan D := fun i m => by have := (den_floor (pr i m)).1; omega
      have z := restore nd md v sub (floor_bound md pr l k)
        (earliest md pr hp (fun i m => lt _ (sub m)) l) u
      rw [Nat.mul_left_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left weight (Nat.le_trans
        (Nat.mul_le_mul_left _ h) z))
      exact fee_bound st (bumpFee u D.length p) (fun i _ => fee_cap ..)
        (by have := (den_floor hp).1; omega)
  next no =>
    rw [zero_gate no] at h; rw [Nat.eq_zero_of_le_zero h]; simp

def lastPaid (p : Nat) (D P : Trials) := p ∈ D ∧ D.erase p ⊆ P

def factor (u : Kind) := floorD (u.k-1)*floorD u.k

noncomputable def payment (u : Kind) (D P : Trials) (p : Nat) (s : State) :=
  floorD (u.k-1)*chargeFee u u.k p s +
    if lastPaid p D P then floorD u.k * chargeFee u (u.k-1) p s else 0

theorem extra_stage (h : Supported u D w) (k : 2 ≤ u.k ∧ u.k ≤ 3)
    (nd : P.Nodup) (ps : ∀ q ∈ P, Prime q) (hp : Prime p)
    (lt : ∀ q ∈ P, q < p) (st : Bounds plan P weight lastBin s) :
    factor u*weight*mass plan P (increase u w p) ≤ den plan P*(2*p-plan p)*payment u D P p s := by
  obtain ⟨md,pr,sz,req,cap⟩ := h
  rw [factor,Nat.mul_assoc _ weight,Nat.mul_assoc (floorD _),payment,Nat.mul_add]
  by_cases m : p ∈ D
  · have sub : D.erase p ⊆ D := fun i e => List.mem_of_mem_erase e
    have eq : (D.erase p).length = u.k-1 := by rw [List.length_erase_of_mem m,sz]
    have a := pay_mask (u := u) (md.erase p) (fun q i => pr q (sub i))
      (fun n e q i => req n e q (sub i)) cap nd ps hp md.not_mem_erase lt (by omega) (by omega) st
    rw [eq] at a
    apply Nat.le_trans _ (Nat.le_add_left ..)
    rw [Nat.mul_left_comm (floorD _)]
    apply Nat.le_trans (Nat.mul_le_mul_left (floorD u.k) a)
    rw [Nat.mul_left_comm]
    simp [lastPaid,m]; split <;> simp [*]
  have a := pay_mask md pr req cap nd ps hp m lt (by omega) (by omega) st
  rw [sz] at a
  apply Nat.le_trans _ (Nat.le_add_right ..)
  apply Nat.le_trans (Nat.mul_le_mul_left (floorD (u.k-1)) a)
  rw [Nat.mul_left_comm]
  split <;> simp

end NDCSGeneral.Q3.Grid
