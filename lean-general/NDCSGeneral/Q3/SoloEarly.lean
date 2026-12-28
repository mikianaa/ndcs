import NDCSGeneral.Q3.SoloMass
import NDCSGeneral.Q3.SoloCheck

namespace NDCSGeneral.Q3.DP
open Case4 Sieve Three

variable {P X : List Nat} {a b : Nat} {U : Slots} {m : Case4}

theorem tab_append (X Y : List Nat) (s : Totals) :
    tab (X++Y) s = tab Y (tab X s) := by
  induction X generalizing s <;> simp [tab, *]

theorem tab_next {j k : Nat} {w z : Totals} (lim : 7+j+k ≤ 262144)
    (h : tab (strip 7 j) blank = w) (e : tab (segment (7+j) k) w = z) :
    tab (strip 7 (j+k)) blank = z := by
  rw [strip_add,strip_segment (b := 7+j) lim,tab_append,h,e]

theorem tab_checked : tab (strip 7 4089) blank = solo14 := by
  have h : tab (strip 7 0) blank = blank := by simp [strip,tab]
  have h := tab_next (by decide) h soloBlock0
  have h := tab_next (by decide) h soloBlock1
  have h := tab_next (by decide) h soloBlock2
  have h := tab_next (by decide) h soloBlock3
  have h := tab_next (by decide) h soloBlock4
  have h := tab_next (by decide) h soloBlock5
  have h := tab_next (by decide) h soloBlock6
  have h := tab_next (by decide) h soloBlock7
  have h := tab_next (by decide) h soloBlock8
  have h := tab_next (by decide) h soloBlock9
  have h := tab_next (by decide) h soloBlock10
  have h := tab_next (by decide) h soloBlock11
  have h := tab_next (by decide) h soloBlock12
  have h := tab_next (by decide) h soloBlock13
  have h := tab_next (by decide) h soloBlock14
  exact h

theorem tab_within : within solo14 := by unfold within; decide +kernel

theorem tiny : primes 5 7 = [5,7] := by
  have e := primes_strip 0 7
  rw [strip_segment (by decide),show primes 5 0 = [] by simp [primes,List.range_succ],
    List.nil_append] at e
  exact e.trans (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem first_two (h : Situation U m a b) :
    weight*envelope sched (copies [1,3,6] U) [5,7] [] ≤
    den sched [5,7]*(smallPrice m + (if a ∈ [5,7] then mainCredit m else 0)) := by
  have f : Leaf 5 := leaf_primes 7 5 (by rw [tiny]; simp)
  have g : Leaf 7 := leaf_primes 7 7 (by rw [tiny]; simp)
  have t := plan_bound (S := []) h f (by simp) (by simp)
  have u := plan_bound (S := [5]) h g (by simp) (by simp [f])
  have v := plan_bound (S := []) h g (by simp) (by simp)
  simp only [envelope,den,show sched 5=2 by decide,show sched 7=2 by decide]
  cases h with
  | centered ha ne all =>
    by_cases y : a=7 <;>
      simp [used,plan,units,ne,Ne.symm ne,y,eq_comm,smallPrice,mainCredit,weight,up] at t u v ⊢ <;> omega
  | ranked ha all only no edges =>
    by_cases x : a=5 <;> by_cases y : a=7 <;> try subst a
    all_goals simp_all [used,plan,units,smallPrice,mainCredit,weight,up,eq_comm] <;> omega
  | paired ha hb ab all only no hit =>
    by_cases x : a=5 <;> by_cases y : a=7 <;> by_cases z : b=5 <;> by_cases k : b=7 <;>
      simp_all [used,plan,units,smallPrice,mainCredit,weight,up,eq_comm] <;> omega

theorem early_solo (h : Situation U m a b) :
    let X := primes 5 4096
    weight*envelope sched (copies [1,3,6] U) X [] ≤
      den sched X*(smallPrice m+total m solo14+sideCredit m+
      (if a ∈ X then mainCredit m else 0)) := by
  have e : primes 5 4096 = [5,7] ++ strip 7 4089 := by
    have z := primes_strip 7 4089
    rw [tiny] at z
    exact z
  have nd := primes_nodup 5 4096
  rw [e] at nd
  have dis (r : Nat) (mr : r ∈ strip 7 4089) : r ∉ hist [] := by
    have := (strip_mem.mp mr).1
    simp [hist]; omega
  have z := solo_tab (P := []) (X := strip 7 4089) (w := blank) h
    (fun r hr => leaf_primes 7 r (by rw [tiny]; simp [hist] at hr; simp; grind))
    (by simp [hist]) (strip_nd ..)
    (fun r hr => ⟨(strip_mem.mp hr).2.2.1,(strip_mem.mp hr).2.2.2.2⟩) dis
    initial (by rw [tab_checked]; exact tab_within)
  have nil : total m blank = 0 := by cases m <;> rfl
  rw [nil,Nat.mul_zero,Nat.add_zero,tab_checked,
    show den sched (hist []) = den sched [5,7] by decide] at z
  have combined := collect_stage (first_two h) z
  dsimp only
  rw [e]
  apply Nat.le_trans combined
  apply Nat.mul_le_mul_left
  have ns := (List.nodup_append.mp nd).2.2
  unfold allowance
  simp only [List.mem_append]
  by_cases i : a ∈ [5,7]
  · have l : a ∉ strip 7 4089 := fun ha => ns a i a ha rfl
    simp only [i,l,↓reduceIte,true_or]
    split <;> omega
  simp only [i,↓reduceIte,false_or]
  split <;> split <;> omega

end NDCSGeneral.Q3.DP
