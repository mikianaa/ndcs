import NDCSGeneral.Q3.SoloEarly

namespace NDCSGeneral.Q3.DP
open Sieve Three Case4

variable {m : Case4} {U : Slots} {a b p : Nat} {X S : List Nat}

def reserve (p j : Nat) := if j ≤ lastBin then base sched p j else 2*3*2^j

theorem noncentre (h : Situation U m a b) (ne : p ≠ a) (S : List Nat) :
    2*plan (used m a b p) a b S ≤ 5*2^S.length := by
  cases h <;> simp only [plan,used,if_neg ne,reduceCtorEq,↓reduceIte] <;>
    (try split) <;> simp only [units] <;> (repeat' first | omega | split)

theorem solo_point (h : Situation U m a b) (hp : Leaf p) (late : 4096 < p)
    (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r) :
    2*capacity (copies [1,3,6] U) S p-sched p ≤ reserve p S.length + centreFee a p S := by
  have c := capacity_limit (copies_max U) S p
  unfold reserve
  split
  · by_cases ne : p=a
    · subst p
      simp only [centreFee,single,Nat.mul_one,if_pos late,if_true,base]
      unfold lastBin at *
      omega
    have z := late_flat late _ (Nat.le_trans
      (Nat.mul_le_mul_left _ (plan_bound h hp ns ps)) (noncentre h ne S))
    rw [show duo p = sched p from if_neg (by omega : ¬p≤4096),base,
      show duo p = sched p from if_neg (by omega : ¬p≤4096)] at z
    exact Nat.le_trans z (Nat.le_add_right ..)
  omega

theorem solo_bill (h : Situation U m a b) (nd : X.Nodup) (pr : ∀ r ∈ X, Leaf r)
    (hi : ∀ r ∈ X, 4096 < r) (ns : S.Nodup) (ps : ∀ r ∈ S, Leaf r)
    (dis : ∀ r ∈ X, r ∉ S) :
    envelope sched (copies [1,3,6] U) X S ≤
      bill sched (byCount reserve) X S + bill sched (centreFee a) X S := by
  rw [←bill_add]
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have hp := pr p (by simp)
    have go (T : List Nat) := ih (S := T) nd (fun r m => pr r (List.mem_cons_of_mem _ m))
      (fun r m => hi r (List.mem_cons_of_mem _ m))
    have rest := fun r m => dis r (List.mem_cons_of_mem p (l := X) m)
    rw [envelope,Nat.add_assoc,bill]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ (solo_point h hp (hi p (by simp)) ns ps))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (go _ ?_ ?_ ?_))
        (Nat.mul_le_mul_left _ (go _ ns ps rest)))
    · exact List.nodup_cons.mpr ⟨dis p (by simp),ns⟩
    · simp [hp]; exact ps
    intro r e
    exact fun g => rest r e ((List.mem_cons.mp g).resolve_left (by rintro rfl; contradiction))

theorem centre_const (a : Nat) (X S : List Nat) :
    bill sched (centreFee a) X S = bill sched (centreFee a) X [] := by
  induction X generalizing S with
  | nil => rfl
  | cons p X ih =>
    rw [bill,bill,ih (p::S),ih S,ih [p]]
    rfl

def lateCredit (a : Nat) := if 4096 < a then 6*10^34 else 0

theorem late_credit (a : Nat) (nd : X.Nodup) (v : valid sched X)
    (hi : ∀ r ∈ X, 4096 < r) :
    weight*bill sched (centreFee a) X [] ≤ den sched X*lateCredit a := by
  unfold lateCredit
  split
  · rename_i h
    have := centre_price (q := a) (by omega) nd v
    unfold weight
    omega
  rename_i h
  rw [bill_vanish [] (by
    intro p m S
    have e := hi p m
    simp [centreFee,single,show p ≠ a by omega])]
  simp

theorem reserve_run :
    run sched reserve lastBin 3 (strip 4096 258048) s1 = (z64-z1,s64) := by
  have z := suffix_run
  rw [later_run (fun _ h => (strip_mem.mp h).1)] at z
  rw [←z]
  apply run_congr
  intro p _ j hj
  exact if_pos hj

theorem solo_suffix (h : Situation U m a b) :
    let X := primes 5 4096
    let Y := strip 4096 258048
    weight*mass sched X.reverse (envelope sched (copies [1,3,6] U) Y) ≤
      den sched X*den sched Y*((z64-z1)+lateCredit a) := by
  have pre : primes 5 4096 = segment 0 4096 := by
    have z := primes_strip 0 4096
    rw [strip_segment (by decide),show primes 5 0 = [] by simp [primes,List.range_succ],
      List.nil_append] at z
    exact z
  have chk : run sched (base sched) lastBin 3 (primes 5 4096) (start weight lastBin) =
      (z1,s1) := by rw [pre]; exact chunk0.1
  have st := (prefix_bound (g := base sched) (c := 3)
    (initial (τ := sched) (W := weight) (k := lastBin)) (primes_valid 4096)
    (fun p _ j _ => base_cap p j)).2
  rw [chk,List.append_nil] at st
  dsimp only at st
  have z := (prefix_bound (g := reserve) (c := 3) st (strip_valid 4096 258048)
    (by intro p _ j hj; simp [reserve,Nat.not_le_of_gt hj])).1
  rw [reserve_run,den_reverse] at z
  dsimp only at z ⊢
  let X := primes 5 4096
  let Y := strip 4096 258048
  have hi : ∀ r ∈ Y, 4096 < r := fun _ e => (strip_mem.mp e).1
  have l := late_credit a (strip_nd ..) (strip_valid _ _) hi
  have u : mass sched X.reverse (envelope sched (copies [1,3,6] U) Y) ≤
      mass sched X.reverse (fun S => bill sched (byCount reserve) Y S + bill sched (centreFee a) Y []) := by
    apply mono
    intro S hs
    have f : ∀ r ∈ S, r ∈ X := fun _ m => List.mem_reverse.mp (hs.subset m)
    rw [←centre_const a Y S]
    apply solo_bill h (strip_nd ..)
      (fun _ e => ⟨(strip_mem.mp e).2.2.1,(strip_mem.mp e).2.2.2.2⟩) hi
      (hs.nodup ((List.reverse_perm _).nodup_iff.mpr (primes_nodup 5 4096)))
      (fun _ m => leaf_primes _ _ (f _ m))
    intro r m n
    exact Nat.not_le_of_gt (hi r m) (primes_mem.mp (f r n)).1
  have v : valid sched X.reverse := fun r e => primes_valid _ r (List.mem_reverse.mp e)
  rw [plus,normal v,den_reverse] at u
  apply Nat.le_trans (Nat.mul_le_mul_left _ u)
  rw [Nat.mul_add,Nat.mul_add (den sched X * _),Nat.mul_left_comm weight (den sched X),
    Nat.mul_assoc (den sched X) _ (lateCredit a)]
  exact Nat.add_le_add z (Nat.mul_le_mul_left _ l)

end NDCSGeneral.Q3.DP
