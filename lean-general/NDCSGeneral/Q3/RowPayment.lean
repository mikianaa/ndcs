import NDCSGeneral.Q3.RowSplit
import NDCSGeneral.Q3.CellCut

namespace NDCSGeneral.Q3.Nine
open Sieve DP Three Cells
open Forward (mass4)
set_option maxHeartbeats 2200000

theorem triple_sum {w r d e i j x y : Nat} (pos : 0 < e)
    (low : 3*(d*e) ≤ 2*(e*i+x)+(e*j+y)) (u : w*x ≤ d*e*r) (v : w*y ≤ d*e*r) :
    3*(d*(w-r)) ≤ w*(i+i+j) := by
  rw [←Nat.mul_assoc]
  apply cancel_rest (B := 2*x+y) pos
  · grind
  grind

noncomputable def charge (f : Nat → Nat) (p : Nat) (S : Trials) :=
  2*capacity f S p - schedule p

noncomputable def fees (x y : Nat → Nat) (p : Nat) (S : Trials) :=
  charge x p S + charge x p S + charge y p S

theorem arbitrary_split {τ x y : Nat → Nat} {X Y : Trials} {W R : Nat}
    (pos : 0 < den τ Y)
    (a : W*mass τ X.reverse (envelope τ x Y) ≤ den τ X*den τ Y*R)
    (b : W*mass τ X.reverse (envelope τ y Y) ≤ den τ X*den τ Y*R)
    (low : 3*den τ (X++Y) ≤ 2*envelope τ x (X++Y) [] + envelope τ y (X++Y) []) :
    3*(den τ X*(W-R)) ≤ W*(envelope τ x X []+envelope τ x X []+envelope τ y X []) := by
  have split (w : Nat → Nat) := DP.split (τ := τ) (w := w) X Y []
  simp only [mass,List.append_nil] at split
  rw [den_append,split x,split y] at low
  exact triple_sum pos low a b

theorem convert_bill (x y : Nat → Nat) (X : Trials) :
    bill schedule (fees x y) X [] =
    envelope schedule x X [] + envelope schedule x X [] + envelope schedule y X [] := by
  rw [as_bill,as_bill]
  unfold fees charge
  rw [bill_add,bill_add]

theorem convert_tab (x y : Nat → Nat) :
    Cells.tab (fees x y) =
    envelope schedule x front [] + envelope schedule x front [] + envelope schedule y front [] :=
  convert_bill x y front

theorem convert_due : due = den schedule front*(weight-rest) := rfl

theorem continued {w : Nat → Nat} (cap : ∀ d, w d ≤ 6) (m : Nat) :
    weight*mass schedule front.reverse (envelope schedule w (strip 262144 m)) ≤
      den schedule front*den schedule (strip 262144 m)*rest := by
  have bd := (tab_upper cells_done.1 six_cap).2
  have z := with_tail bd (schedule_limit m) (by decide +kernel) cap
  rw [den_reverse] at z
  exact z

theorem triple_pay {x y : Nat → Nat} (cx : ∀ d, x d ≤ 6) (cy : ∀ d, y d ≤ 6) (m : Nat)
    (low : 3*den schedule (front++strip 262144 m) ≤
      2*envelope schedule x (front++strip 262144 m) [] +
      envelope schedule y (front++strip 262144 m) []) :
    3*due ≤ weight * tab (fees x y) := by
  let Y := strip 262144 m
  have pos : 0 < den schedule Y := den_pos (valid_schedule _ _)
  rw [convert_tab,convert_due]
  exact arbitrary_split pos (continued cx m) (continued cy m) low

variable {s : Family} {b r : Int}
theorem pool_bound (s : Family) (b r : Int) (n : Nat) :
    mass4 s b r (n*5) ≤ pool s r n := by
  let F := fun k => Tagged s b r k (n*5)
  have cons (k : Nat) (L : List Nat) :
      Sieve.count (k::L) F = bit (F k) + Sieve.count L F := by
    by_cases h : F k <;> simp [Sieve.count,h,bit,Nat.add_comm]
  let B := s.mem (15*n) ∧ s.a (15*n)%3 = r%3
  let C := s.mem (30*n) ∧ s.a (30*n)%3 = r%3
  have odd (h : Slot s b r 3 (n*5)) : B := by
    unfold B; rw [show 15*n=3*(n*5) by omega]; exact ⟨h.1,h.2.2 (by decide)⟩
  have even (h : Slot s b r 6 (n*5)) : C := by
    unfold C; rw [show 30*n=6*(n*5) by omega]; exact ⟨h.1,h.2.2 (by decide)⟩
  have either (h : F 2) : B ∨ C := h.2.imp odd even
  have both (h : F 3) : B ∧ C := ⟨odd h.2.1,even h.2.2.1⟩
  have y : bit (F 2) + bit (F 3) ≤ bit B + bit C := by
    unfold bit; split <;> split <;> split <;> split <;> grind
  change Sieve.count [0,1,2,3] F ≤ 2 + bit B + bit C
  simp only [cons,show Sieve.count [] F = 0 by rfl]
  have := bit_le (F 0)
  have := bit_le (F 1)
  omega

noncomputable def high (s : Family) (r : Int) (f : Nat → Nat) (n : Nat) :=
  f n + pool s r n

theorem row_pay {f : Nat → Nat} (cov : Covers s) (good : Good s b r)
    (pivot : mass4 s b r 5 ≤ 2)
    (l : ∀ n, ¬5 ∣ n → mass4 s b r n ≤ f n) (c : ∀ n, f n ≤ 2) :
    3*due ≤ weight * tab (fees f (high s r f)) := by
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
  apply triple_pay (fun i => Nat.le_trans (c i) (by decide))
    (fun i => Nat.add_le_add (c i) (pool_lim s r i)) m
  exact five_split cov good lim order v pivot l (fun n _ => pool_bound s b r n)

end NDCSGeneral.Q3.Nine
