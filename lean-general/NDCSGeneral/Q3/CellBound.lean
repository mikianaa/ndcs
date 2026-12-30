import NDCSGeneral.Q3.CellData

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three

def DualSpec (X : List Nat) (s t : State) (u v : Nat) :=
  run schedule sixFee lastBin 36 X s = (u,t) ∧ run schedule fiveFee lastBin 30 X s = (v,t)

theorem dual_spec (X : List Nat) (s : State) :
    DualSpec X s (dual X s).2.2 (dual X s).1 (dual X s).2.1 := by
  induction X generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p X ih =>
    obtain ⟨a,b⟩ := ih (step lastBin (2*p-schedule p) s)
    rw [DualSpec,run,run,a,b,dual]
    exact ⟨rfl,rfl⟩

def To (n : Nat) (t : State) (u v : Nat) :=
  DualSpec (strip 5 n) (start weight lastBin) t u v

theorem cell_initial : To 0 (start weight lastBin) 0 0 := ⟨rfl,rfl⟩

theorem cell_more {n : Nat} (m : Nat) {t r : State} {u v a b : Nat} (lim : 5+n+m ≤ 262144)
    (prev : To n t u v) (part : dual (segment (5+n) m) t = (a,b,r)) :
    To (n+m) r (u+a) (v+b) := by
  have h := dual_spec (segment (5+n) m) t
  rw [part] at h
  obtain ⟨hu,hv⟩ := h
  obtain ⟨pu,pv⟩ := prev
  unfold To DualSpec
  rw [strip_add,strip_segment lim,run_join,run_join,pu,pv]
  dsimp only
  rw [hu,hv]
  exact ⟨rfl,rfl⟩

theorem valid_schedule (b n : Nat) : valid schedule (strip b n) := by
  intro p h
  have := (strip_mem.mp h).2.2.1
  rw [schedule]
  by_cases big : 262144 < p
  · rw [if_pos big]; exact strip_valid b n _ h
  rw [if_neg big]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 2) (by omega)

theorem schedule_limit (n : Nat) : Limit schedule (strip 262144 n) weight (rate 0) := by
  intro w c cap S
  have same : ∀ p ∈ strip 262144 n, schedule p = sched p :=
    fun p h => if_pos (strip_mem.mp h).1
  obtain ⟨e,z⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (tail_limit n w c cap S)

theorem enough_max (j k : Nat) : enough j k ≤ 2^j := by
  induction j generalizing k with
  | zero => simp [enough]; split <;> decide
  | succ j ih =>
    rw [enough,Nat.pow_succ]; have := ih k; have := ih (k-1); omega

theorem six_cap (p j : Nat) : sixFee p j ≤ 2*36*2^j := by
  simp only [sixFee]; omega

theorem five_cap (p j : Nat) : fiveFee p j ≤ 2*30*2^j := by
  have := enough_max j 4
  simp only [fiveFee]; omega

noncomputable def front := strip 5 262139
noncomputable def total := den schedule front
noncomputable def tab (g : Nat → Test) := bill schedule g front []
def rest := up (rate 0*6^3*cell128.cube) weight
noncomputable def due := total * (weight-rest)

theorem rest_margin : 6*(weight-rest) > cost6 ∧ 5*(weight-rest) > cost5 := by decide +kernel

theorem tab_upper {g : Nat → Nat → Nat} {c z : Nat}
    (v : run schedule g lastBin c front (start weight lastBin) = (z,cell128))
    (h : ∀ p j, g p j ≤ 2*c*2^j) :
    weight*tab (byCount g) ≤ total*z ∧ Bounds schedule front.reverse weight lastBin cell128 := by
  have e := prefix_bound (g := g) (c := c) (initial (τ := schedule) (W := weight) (k := lastBin))
    (valid_schedule 5 262139) (fun p _ j _ => h p j)
  unfold front at v
  rw [v,List.append_nil] at e
  simpa only [mass,den,Nat.one_mul] using e

theorem cancel_rest {W R D E A B : Nat} (pos : 0 < E)
    (low : D*E ≤ E*A+B) (hi : W*B ≤ D*E*R) : D*(W-R) ≤ W*A := by
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_sub,Nat.sub_mul]
  apply Nat.sub_le_of_le_add
  have := Nat.mul_le_mul_left W low
  grind

theorem tab_lower (bd : Bounds schedule front.reverse weight lastBin cell128)
    {w : Nat → Nat} (cap : ∀ d, w d ≤ 6) (m : Nat)
    (low : den schedule (front++strip 262144 m) ≤ envelope schedule w (front++strip 262144 m) []) :
    due ≤ weight * tab (fun p S => 2*capacity w S p-schedule p) := by
  let Y := strip 262144 m
  have pos : 0 < den schedule Y := den_pos (valid_schedule _ _)
  have e := DP.split (τ := schedule) (w := w) front Y []
  simp only [mass,List.append_nil] at e
  have z := with_tail bd (schedule_limit m) (by decide +kernel) cap
  rw [den_reverse] at z
  change weight*mass schedule front.reverse (envelope schedule w Y) ≤ total*den schedule Y*rest at z
  rw [den_append,e] at low
  unfold tab
  rw [←as_bill]
  exact cancel_rest pos low z

end NDCSGeneral.Q3.Cells
