import NDCSGeneral.Q3.ExtraPrefix

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Cells

variable {u : Kind} {D P S X : Trials} {w : Nat → Nat} {p k c : Nat}

def Power (u : Kind) (k c : Nat) :=
  ∀ t n x, 2^(u.k-1)*x ≤ u.add*n → k*delta t (u.base*n) x ≤ 2*(n*c)-t

theorem power_yes : Power yes7 10 15 := by
  intro t n x
  change 2*x ≤ 1*n → 10*delta t (10*n) x ≤ _
  unfold delta; omega

theorem power_plain : Power no7 12 8 := by
  intro t n x
  change 4*x ≤ 1*n → 12*delta t (5*n) x ≤ _
  unfold delta; omega

theorem power_twice : Power both7 10 15 := by
  intro t n x
  change 4*x ≤ 2*n → 10*delta t (10*n) x ≤ _
  unfold delta; omega

theorem far_bound (hw : Supported u D w) (power : Power u k c)
    (nd : S.Nodup) (pr : ∀ q ∈ S, Prime q) (hp : Prime p) :
    k*increase u w p S ≤ 2*capacity (fun _ => c) S p-plan p := by
  obtain ⟨md,pm,sz,req,cap⟩ := hw
  let E := D.erase p
  have sub : E ⊆ D := fun i m => List.mem_of_mem_erase m
  have pe : ∀ q ∈ E, Leaf q := fun q m => (pm q (sub m)).1
  have e := forced (md.erase p) pe (fun n m q i => req n m q (sub i)) cap nd
    (fun q m => (pr q m).1) p
  rw [odds_gate hp.1 md.not_mem_erase pe] at e
  have le : u.k-1 ≤ E.length := by
    by_cases a : p ∈ D
    · unfold E; rw [List.length_erase_of_mem a,sz]; exact Nat.le_refl _
    unfold E; rw [List.erase_of_not_mem a,sz]; omega
  rw [constant_cap]
  apply power
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
  apply Nat.le_trans e
  split <;> simp

theorem far_bill (hw : Supported u D w) (power : Power u k c)
    (nd : S.Nodup) (pr : ∀ q ∈ S, Prime q) (nx : X.Nodup) (px : ∀ q ∈ X, Prime q)
    (ds : ∀ q ∈ X, q ∉ S) :
    k*bill plan (increase u w) X S ≤ envelope plan (fun _ => c) X S := by
  induction X generalizing S with
  | nil => simp [bill,envelope]
  | cons p X ih =>
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have hp := px p (by simp)
    have rest (q) (m : q ∈ X) := px q (List.mem_cons_of_mem _ m)
    have a := ih (S := p::S) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩)
      (by simp [hp]; exact pr) nx rest (fun q m g =>
        ds q (List.mem_cons_of_mem _ m) ((List.mem_cons.mp g).resolve_left (by rintro rfl; contradiction)))
    have b := ih nd pr nx rest (fun q m => ds _ (List.mem_cons_of_mem _ m))
    rw [bill,envelope,Nat.mul_add,←Nat.mul_assoc,Nat.mul_add k,Nat.mul_left_comm k 2,
      Nat.mul_left_comm k (2*p-plan p-2),←Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (far_bound hw power nd pr hp))
      (Nat.mul_le_mul_left _ a)) (Nat.mul_le_mul_left _ b)

theorem bill_join (f : Nat → Test) (X Y P : List Nat) :
    mass plan P (bill plan f (X++Y)) =
      den plan Y * mass plan P (bill plan f X) +
      mass plan (X.reverse++P) (bill plan f Y) := by
  induction X generalizing P with
  | nil =>
    have e : bill plan f [] = fun _ => 0 := by funext; rfl
    simp [e,zero_mass]
  | cons p X ih =>
    rw [List.cons_append,bill_step,bill_step,den_append,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    grind

theorem state_scan (v : valid plan X) (m : Meter)
    (st : Bounds plan P weight lastBin m.st) :
    Bounds plan (X.reverse++P) weight lastBin (scan X m).st := by
  induction X generalizing m P with
  | nil => exact st
  | cons p X ih =>
    have := v p (by simp)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,scan]
    exact ih (valid_cons v) (tick p m) (advance st (by omega))

theorem far_price (hw : Supported u D w) (power : Power u k c) (n z : Nat)
    (pos : 0 < k) (ok : up (rate 0*c^3*meter128.st.cube) weight ≤ k*z) :
    weight*mass plan route.reverse (bill plan (increase u w) (strip 262144 n)) ≤
      den plan route*den plan (strip 262144 n)*z := by
  have a := state_scan (X := route) (valid_plan _ _) seed initial
  rw [List.append_nil,show scan route seed=meter128 from grid_scan] at a
  have e := with_tail (w := fun _ => c) (c := c) a (limit_plan n) (by decide +kernel)
    (fun _ => Nat.le_refl _)
  rw [den_reverse] at e
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm k weight,Nat.mul_left_comm k (den plan route*_)]
  apply Nat.le_trans _ (Nat.le_trans e (Nat.mul_le_mul_left _ ok))
  apply Nat.mul_le_mul_left
  rw [←scale]; apply mono
  intro S hs
  have nd : route.reverse.Nodup := (List.reverse_perm _).nodup_iff.mpr (strip_nd _ _)
  have sub : S ⊆ strip 7 262137 := fun _ m => List.mem_reverse.mp (hs.subset m)
  exact far_bill hw power (hs.nodup nd)
    (fun i m => ⟨(usable_strip (by decide) (sub m)).1,(strip_mem.mp (sub m)).1⟩)
    (strip_nd _ _) (fun i m => ⟨(usable_strip (by decide) m).1,by have := (strip_mem.mp m).1; omega⟩)
    (fun i m y => Nat.not_le_of_gt (strip_mem.mp m).1 (strip_mem.mp (sub y)).2.1)

end NDCSGeneral.Q3.Grid
