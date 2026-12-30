import NDCSGeneral.Q3.TwoShape

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b r z : Int} {a c p : Nat} {D S P : List Nat}

def switched (a c p : Nat) (P : List Nat) := (p=a ∧ c ∈ P) ∨ (p=c ∧ a ∈ P)
instance (a c p : Nat) (P : List Nat) : Decidable (switched a c p P) := by
  unfold switched; infer_instance

noncomputable def extraPay (s : Family) (b z : Int) (p : Nat) (S : List Nat) :=
  addition (schedule p) (2^S.length) (capacity (more s b z) S p)

theorem restore_price (md : D.Nodup) (pr : ∀ i ∈ D, Usable i) (needs : Needs s b z D)
    (nd : P.Nodup) (le : ∀ i ∈ P, Leaf i) (hp : Leaf p) (np : p ∉ D) :
    mass schedule P (extraPay s b z p) ≤ mass schedule P (gate D (bonus (schedule p) D.length)) :=
  mono fun _ hs => needs_gate md (fun i m => (pr i m).1) needs (hs.nodup nd)
    (fun _ m => le _ (hs.subset m)) hp np

theorem one_restore (h : Needs s b z [a]) (ha : Usable a) (ne : p ≠ a)
    (nd : P.Nodup) (le : ∀ i ∈ P, Leaf i) (hp : Leaf p) (fst : p=7 → P=[]) :
    48*mass schedule P (extraPay s b z p) ≤
    if a ∈ P then mass schedule P (fun S => flexFee p S.length) else 0 := by
  have pr : ∀ i ∈ [a], Usable i := by simpa using ha
  have v := valid_marks pr
  have md : [a].Nodup := by simp
  have x := restore_price md pr h nd le hp (by simpa using ne)
  split
  · next m =>
      have n : p ≠ 7 := fun e => by rw [fst e] at m; contradiction
      have y := restored nd md v (schedule p) 6 (by rw [den,den,Nat.mul_one]; exact floor12 ha)
      have j := Nat.le_trans (Nat.mul_le_mul_left 6 x) y
      rw [show 48=8*6 by rfl,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ j)
      rw [←scale]
      apply mono
      intro S _
      rw [flexFee,if_neg n]
      exact Nat.le_refl _
  next m =>
    have zero : mass schedule P (gate [a] (bonus (schedule p) [a].length)) = 0 := by
      rw [←zero_mass (τ := schedule) (P := P)]
      apply agree
      intro S hs
      simp [gate,show a ∉ S from fun k => m (hs.subset k)]
    rw [zero] at x; omega

theorem extra_step (cl : Clean s) (ha : Point s b z a) (hc : Point s b z c) (ac : a ≠ c)
    (nd : P.Nodup) (le : ∀ i ∈ P, Leaf i) (hp : Leaf p) (fst : p=7 → P=[]) :
    48*mass schedule P (extraPay s b z p) ≤
      mass schedule P (fun S => addition (schedule p) (4*2^S.length) (2^S.length)) +
      if switched a c p P then mass schedule P (fun S => flexFee p S.length) else 0 := by
  by_cases u : p=a
  · subst p
    have req : Needs s b z [c] := by
      intro n e i m; rw [List.mem_singleton.mp m]; exact point_rule cl hc e
    apply Nat.le_trans (one_restore req hc.1 ac nd le hp fst)
    simp [switched,ac]
  by_cases v : p=c
  · subst p
    have req : Needs s b z [a] := by
      intro n e i m; rw [List.mem_singleton.mp m]; exact point_rule cl ha e
    apply Nat.le_trans (one_restore req ha.1 u nd le hp fst)
    simp [switched,u]
  have d : [a,c].Nodup := by simp [ac]
  have pr : ∀ i ∈ [a,c], Usable i := by simp [ha.1,hc.1]
  have req : Needs s b z [a,c] := by
    intro n e i m
    rcases List.mem_cons.mp m with rfl|m
    · exact point_rule cl ha e
    rw [List.mem_singleton.mp m]; exact point_rule cl hc e
  have g := restore_price d pr req nd le hp (by simp [u,v])
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) (Nat.le_trans
    (restored nd d (valid_marks pr) _ _ (two_floor ha.1 hc.1 ac)) (Nat.le_add_right ..))

theorem two_stage {w : State} (lay : Layout s b r z)
    (cl : Clean s) (ha : Point s b z a) (hc : Point s b z c) (ac : a ≠ c)
    (nd : P.Nodup) (le : ∀ i ∈ P, Leaf i) (hp : Usable p) (fst : p=7 → P=[])
    (st : Bounds schedule P weight lastBin w) :
    let d := 2*p-schedule p
    48*weight * mass schedule P (bothRows s b r z p) ≤ den schedule P * d *
      (fee lastBin 540 d (fixedFee p) w + if switched a c p P then fee lastBin 24 d (flexFee p) w else 0) := by
  have z1 := extra_step cl ha hc ac nd le hp.1 fst
  have y : mass schedule P (bothRows s b r z p) ≤ mass schedule P
      (fun S => baseCost (schedule p) (2^S.length) + extraPay s b z p S) :=
    mono fun S _ => paired_bound lay p S
  rw [plus] at y
  have e := Nat.mul_le_mul_left 48 y
  rw [Nat.mul_add] at e
  have t := Nat.le_trans e (Nat.add_le_add (Nat.le_refl _) z1)
  rw [←Nat.add_assoc,←scale 48 (fun S => baseCost (schedule p) (2^S.length)),←plus] at t
  have hd : 0 < 2*p-schedule p := Nat.lt_of_lt_of_le (by decide) (floor12 hp)
  have main := fee_bound (c := 540) st (fixedFee p) (fun _ _ => base_cap2 ..) hd
  have inc := fee_bound (c := 24) st (flexFee p) (fun _ _ => inc_cap2 ..) hd
  dsimp only
  rw [Nat.mul_comm 48,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left weight t)
  rw [Nat.mul_add,Nat.mul_add (den schedule P * _)]
  apply Nat.add_le_add main
  split
  · exact inc
  simp

end NDCSGeneral.Q3.Cells
