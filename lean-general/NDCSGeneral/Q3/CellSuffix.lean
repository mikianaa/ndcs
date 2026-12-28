import NDCSGeneral.Q3.OneMeter

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {P X Y : List Nat} {s : Family} {b r : Int} {p q : Nat}

theorem bill_join (f : Nat → Test) (X Y P : List Nat) :
    mass schedule P (bill schedule f (X++Y)) =
      den schedule Y * mass schedule P (bill schedule f X) +
      mass schedule (X.reverse++P) (bill schedule f Y) := by
  induction X generalizing P with
  | nil =>
    have e : bill schedule f [] = fun _ => 0 := by funext; rfl
    simp [e,zero_mass]
  | cons p X ih =>
    rw [List.cons_append,bill_step,bill_step,den_append,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    grind

theorem invoice_join {g : Nat → Test} {u z : Nat}
    (h : weight*bill schedule g X [] ≤ den schedule X*u)
    (k : weight*mass schedule X.reverse (bill schedule g Y) ≤ den schedule X*den schedule Y*z) :
    weight*bill schedule g (X++Y) [] ≤ den schedule (X++Y)*(u+z) := by
  have e := bill_join g X Y []
  rw [mass,mass,List.append_nil] at e
  rw [e,den_append,Nat.mul_add,Nat.mul_add (den schedule X * _),Nat.mul_left_comm weight]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))) k

def fine (q p : Nat) (_ : List Nat) := if p=q then 6 else 0

theorem late_fine (v : valid schedule X) (nd : X.Nodup) (large : ∀ p ∈ X, 4096 < p)
    (q : Nat) (S : List Nat) : 1000*bill schedule (fine q) X S ≤ 3*den schedule X := by
  induction X generalizing S with
  | nil => simp [bill]
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have d := high_d (p := p) (by have := large p (by simp); omega)
    rw [bill,den]
    by_cases e : p=q
    · subst p
      have z (A : List Nat) : bill schedule (fine q) X A = 0 := by
        apply bill_vanish
        intro p h R
        exact if_neg (fun e : p=q => np (e ▸ h))
      rw [z,z,fine,if_pos rfl]
      have := Nat.mul_le_mul_right (den schedule X) d
      simp only [Nat.mul_zero,Nat.add_zero]
      omega
    specialize ih (valid_cons v) nd (fun a h => large a (List.mem_cons_of_mem _ h))
    rw [fine,if_neg e,Nat.zero_mul,Nat.zero_add,Nat.mul_add,Nat.mul_left_comm 1000 2,
      Nat.mul_left_comm 1000 (2*p-schedule p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _)))
    rw [←Nat.add_mul,show 2+(2*p-schedule p-2)=2*p-schedule p by omega]
    exact Nat.le_of_eq (by ac_rfl)

theorem late_point (cl : Clean s) (hq : Leaf q) (e : Extra s b r q)
    (hp : Leaf p) (S : List Nat) :
    row s b r 2 p S ≤ byCount sixFee p S + fine q p S := by
  have a := capacity_limit (fun u => show more s b r u ≤ 1 from bit_le _) S p
  have l := capacity_limit (pool_lim s r) S p
  simp only [row,byCount,sixFee,fine]
  split
  · omega
  next ne =>
    have h := omit_pivot (f := more s b r) (fun _ => bit_le _)
      (through_extra cl hq e (d := p) (fun d => ne (leaf_eq hq hp d).symm)).1 S
    omega

noncomputable def early := strip 5 4091
noncomputable def late := strip 4096 258048

def firstCost :=
  5513223642377120104825155399554495903 + 115015002489106422933954669752924690

theorem early_run :
    run schedule sixFee lastBin 36 early (start weight lastBin) = (firstCost,cell2) :=
  (cell_more 2048 (by decide) (cell_more 2043 (by decide) cell_initial cellBlock0) cellBlock1).1

theorem suffix_price :
    weight*mass schedule early.reverse (bill schedule (byCount sixFee) late) ≤
      den schedule early * den schedule late * (cost6-firstCost) := by
  have h := (prefix_bound (g := sixFee) (c := 36) (initial (τ := schedule)
    (W := weight) (k := lastBin)) (valid_schedule 5 4091) (fun p _ j _ => six_cap p j)).2
  rw [List.append_nil,show run schedule sixFee lastBin 36 (strip 5 4091) _ = _ from early_run] at h
  have v := prefix_bound (g := sixFee) (c := 36) h (valid_schedule 4096 258048)
    (fun p _ j _ => six_cap p j)
  have c : run schedule sixFee lastBin 36 (early++late) (start weight lastBin) = (cost6,cell128) := by
    unfold early late
    rw [←strip_add]
    exact cells_done.1
  rw [run_join,early_run] at c
  dsimp only at c
  have eq := (Prod.mk.inj c).1
  rw [←eq,Nat.add_sub_cancel_left]
  rw [den_reverse] at v
  exact v.1

theorem suffix_bound (cl : Clean s) (hq : Leaf q) (e : Extra s b r q) :
    weight*mass schedule early.reverse (bill schedule (row s b r 2) late) ≤
      den schedule early*den schedule late*(cost6-firstCost+3*10^33) := by
  have le : mass schedule early.reverse (bill schedule (row s b r 2) late) ≤
      mass schedule early.reverse (bill schedule (byCount sixFee) late) +
      mass schedule early.reverse (bill schedule (fine q) late) := by
    rw [←plus]
    apply mono
    intro S _
    rw [←bill_add]
    apply bill_mono
    exact fun p h R _ => late_point cl hq e
      ⟨(strip_mem.mp h).2.2.1,(strip_mem.mp h).2.2.2.2⟩ R
  apply Nat.le_trans (Nat.mul_le_mul_left weight le)
  rw [Nat.mul_add,Nat.mul_add (den schedule early * _)]
  apply Nat.add_le_add suffix_price
  have z : 1000 * mass schedule early.reverse (bill schedule (fine q) late) ≤
      den schedule early * (3*den schedule late) := by
    have v : valid schedule early.reverse := fun p h => valid_schedule 5 4091 p (List.mem_reverse.mp h)
    rw [←scale,←den_reverse schedule early,←normal v]
    apply mono
    exact fun S _ => late_fine (valid_schedule _ _) (strip_nd ..) (fun _ m => (strip_mem.mp m).1) q S
  rw [show weight = 10^33*1000 by decide +kernel,Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (Nat.le_of_eq (by ac_rfl))

end NDCSGeneral.Q3.Cells
