import NDCSGeneral.Q3.OneShape

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r : Int} {p q : Nat} {P X : List Nat} {w : State}

def past (P : List Nat) := P ++ [7]

theorem ordinary_cap (p j : Nat) : ordinary p j ≤ 2*80*2^j := by
  unfold ordinary longPrice
  omega

theorem past_exact (nd : (past P).Nodup) (p : Nat) :
    mass schedule (past P) (charged p 7) = mass schedule P (fun S => ordinary p S.length) ∧
    mass schedule (past P) (fun S => 10*2^S.length) = mass schedule P (fun S => extraCost S.length) := by
  have e : (past P).Perm (7::P) := List.perm_append_comm
  have h := (List.nodup_cons.mp (e.nodup_iff.mp nd)).1
  constructor
  · rw [mass_perm e (charged_perm p 7),mass]
    apply agree
    intro S hs
    have n : 7 ∉ S := fun k => h (hs.subset k)
    simp [charged,n,ordinary,longPrice,show schedule 7 = 2 by decide,Nat.pow_succ]
    omega
  rw [mass_perm e (by intro A B k; rw [k.length_eq]),mass]
  apply agree
  intro S _
  simp only [List.length_cons,extraCost,show schedule 7 = 2 by decide,Nat.pow_succ]
  omega

theorem one_stage (cl : Clean s) (hq : Leaf q) (e : Extra s b r q)
    (nd : (past P).Nodup) (pr : ∀ i ∈ past P, Leaf i)
    (hp : Leaf p) (hi : p > 7) (st : Bounds schedule P weight lastBin w) :
    let d := 2*p-schedule p
    weight * mass schedule (past P) (row s b r 2 p) ≤ den schedule P * d *
      (fee lastBin 80 d (ordinary p) w + if p=q then fee lastBin 70 d extraCost w else 0) := by
  have l : 7 ≤ q := by
    have := hq.1; have := hq.ordinary.2.2.1; have := e.1.2
    have : q ≠ 5 := fun eq => e.1.2 (by rw [eq]; decide)
    omega
  have z := prefer_seven nd (by simp [past]) hq l p
  obtain ⟨a,c⟩ := past_exact nd p
  rw [a] at z
  have d : 0 < 2*p-schedule p := Nat.lt_of_lt_of_le (by decide) (seven_min hp (by omega))
  have main := Nat.le_trans (Nat.mul_le_mul_left weight z)
    (fee_bound (c := 80) st (ordinary p) (fun j _ => ordinary_cap ..) d)
  have inc := fee_bound (c := 70) st extraCost (fun _ _ => Nat.le_refl _) d
  rw [←c] at inc
  have lo : mass schedule (past P) (row s b r 2 p) ≤ mass schedule (past P)
      (fun S => charged p q S + if p=q then 10*2^S.length else 0) :=
    mono (fun S hs => row_charge cl hq e (hs.nodup nd) (fun i m => pr _ (hs.subset m)) hp)
  dsimp only
  apply Nat.le_trans (Nat.mul_le_mul_left _ lo)
  by_cases eq : p=q
  · simp only [if_pos eq,plus,Nat.mul_add]
    exact Nat.add_le_add main inc
  simpa only [if_neg eq,Nat.add_zero] using main

def credit (q : Nat) (X : List Nat) (v : Nat) := if q ∈ X then v else 0

theorem meter_step (q p : Nat) (np : p ∉ X) (w : State) :
    let d := 2*p-schedule p
    let u := meter X (step lastBin d w)
    (fee lastBin 80 d (ordinary p) w + if p=q then fee lastBin 70 d extraCost w else 0) +
      (u.1+credit q X u.2) ≤ (meter (p::X) w).1 + credit q (p::X) (meter (p::X) w).2 := by
  simp only [meter,credit,List.mem_cons]
  by_cases eq : p=q
  · subst q; simp only [np,true_or,if_true,if_false]; omega
  simp only [eq,Ne.symm eq,if_false,false_or]
  split <;> omega

theorem one_prefix (cl : Clean s) (hq : Leaf q) (e : Extra s b r q)
    (nd : (past P).Nodup) (pr : ∀ i ∈ past P, Leaf i)
    (nx : X.Nodup) (px : ∀ i ∈ X, Leaf i ∧ i > 7) (ds : ∀ i ∈ X, i ∉ past P)
    (st : Bounds schedule P weight lastBin w) :
    weight * mass schedule (past P) (bill schedule (row s b r 2) X) ≤
      den schedule P * den schedule X * ((meter X w).1 + credit q X (meter X w).2) := by
  induction X generalizing P w with
  | nil =>
    have z : bill schedule (row s b r 2) [] = fun _ => 0 := by funext; rfl
    rw [z,zero_mass,Nat.mul_zero]; exact Nat.zero_le _
  | cons p X ih =>
    obtain ⟨hp,hi⟩ := px p (by simp)
    have hd : 2 ≤ 2*p-schedule p := Nat.le_trans (by decide) (seven_min hp (by omega))
    obtain ⟨np,nx⟩ := List.nodup_cons.mp nx
    have pre := one_stage cl hq e nd pr hp hi st
    have recu := ih (P := p::P) (List.nodup_cons.mpr ⟨ds p (by simp),nd⟩)
      (by change ∀ i ∈ p::past P, Leaf i; simp [hp]; exact pr)
      nx (fun i m => px i (List.mem_cons_of_mem _ m))
      (fun i m a => ds i (List.mem_cons_of_mem _ m)
        ((List.mem_cons.mp a).resolve_left (by rintro rfl; contradiction))) (advance st hd)
    rw [show past (p::P) = p::past P by rfl,den] at recu
    rw [bill_step,den,Nat.mul_add,Nat.mul_left_comm weight]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ pre) recu)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (meter_step q p np w))
    rw [Nat.mul_add (den schedule P * ((2*p-schedule p)*den schedule X))]
    exact Nat.le_of_eq (by ac_rfl)

end NDCSGeneral.Q3.Cells
