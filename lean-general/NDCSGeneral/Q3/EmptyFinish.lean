import NDCSGeneral.Q3.EmptyBoard
import NDCSGeneral.Q3.EmptyTotal

namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
variable {s : Family} {b r : Int}

noncomputable def combined (s : Family) (b r : Int) (n : Nat) :=
  baseRow s b r n + liftRow s b r n

theorem cost_identity (s : Family) (b r : Int) (X : Trials) :
    3*envelope schedule (baseRow s b r) X [] + envelope schedule (combined s b r) X [] =
      bill schedule (pivotCost s b r) X [] := by
  let f := fun p R => 2*capacity (baseRow s b r) R p-schedule p
  let g := fun p R => 2*capacity (combined s b r) R p-schedule p
  have eq : pivotCost s b r = fun p R => (f p R + f p R) + f p R + g p R := by
    funext p R
    unfold pivotCost hinges f g combined
    rw [cap_add]
    omega
  rw [as_bill,as_bill,eq,bill_add,bill_add,bill_add]
  unfold f g; omega

theorem long_bill (a : ShortBill s b r) :
    weight*bill schedule (pivotCost s b r) front [] ≤
      Cells.total*(3720*10^33+totalFee) := by
  have lo (p : Nat) (S : Trials) : pivotCost s b r p S ≤ byCount fullFee p S := by
    have := capacity_limit (base_limit s b r) S p
    have := capacity_limit (lift_limit s b r) S p
    unfold pivotCost hinges byCount fullFee
    omega
  have eq : front = early++late := by unfold front early late; rw [←strip_add]
  unfold Cells.total
  rw [eq]
  apply invoice_join a
  apply Nat.le_trans _ full_late
  apply Nat.mul_le_mul_left
  apply mono
  intro S _
  exact bill_mono (fun p _ R _ => lo p R)

def carry (c : Nat) := up (rate 0*c^3*cell128.cube) weight

theorem end_price {w : Nat → Nat} {c : Nat} (h : ∀ n, w n ≤ c) (m : Nat) :
    weight*mass schedule front.reverse (envelope schedule w (strip 262144 m)) ≤
      Cells.total*den schedule (strip 262144 m)*carry c := by
  have t := with_tail (tab_upper cells_done.1 six_cap).2 (schedule_limit m) (by decide +kernel) h
  rw [den_reverse] at t
  exact t

theorem empty_margin :
    (3720*10^33+totalFee)+(3*carry 3 + carry 7) < 4*weight := by decide +kernel

theorem cancel_bill {d e a c u v W A R J : Nat} (pos : 0 < d) (nonzero : 0 < e)
    (l : 4*(d*e) ≤ 3*(e*a+u)+(e*c+v))
    (x : W*(3*a+c) ≤ d*A) (y : W*u ≤ d*e*R) (z : W*v ≤ d*e*J)
    (lt : A+(3*R+J) < 4*W) : False := by
  have t := Nat.mul_le_mul_left W l
  have f := Nat.mul_le_mul_left e x
  have g := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos pos nonzero)
  grind

theorem empty (s : Family) (b r : Int) (l : LastRow s b r) (none : ¬HasC s b r) :
    ¬Covers s := by
  intro cov
  obtain ⟨m,hm⟩ := s.finite
  have lim : Bound s (5+(262139+m)) := fun i a => Nat.le_trans (hm i a) (by omega)
  have order : (5::(front++strip 262144 m)).Perm (primes 5 (5+(262139+m))) := by
    have e : primes 5 5 = [5] := by
      have h : Atom 5 := ⟨leaf5.ordinary.1,leaf5.2⟩
      simp [primes,List.range_succ,h]
    rw [primes_strip,e,strip_add]; exact .refl _
  have v : valid schedule (front++strip 262144 m) := by
    have h := valid_schedule 5 (262139+m)
    rw [strip_add] at h; exact h
  have one := (Ten.leaf_cap l leaf5).2 (fun a => none ⟨5,leaf5,a⟩)
  have pay := Nine.peel (lo := baseRow s b r) (hi := combined s b r) (k := 4)
    cov l.good lim order v leaf5 (by decide) (by omega)
    (fun _ => off_bound l) (fun i d => Nat.add_le_add (off_bound l d) (raised_bound s b r i))
  have spl (w : Nat → Nat) := DP.split (τ := schedule) (w := w) front (strip 262144 m) []
  simp only [mass,List.append_nil] at spl
  rw [den_append,spl,spl] at pay
  have a := long_bill (all_grades l none)
  rw [←cost_identity] at a
  exact cancel_bill front_positive (den_pos (valid_schedule 262144 m)) pay a
    (end_price (base_limit s b r) m) (end_price (w := combined s b r) (c := 7)
      (fun i => Nat.add_le_add (base_limit s b r i) (lift_limit s b r i)) m) empty_margin

end NDCSGeneral.Q3.Twelve
