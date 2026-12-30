import NDCSGeneral.Q3.LongPrefix
import NDCSGeneral.Q3.LongData

namespace NDCSGeneral.Q3.Wide
open DP Sieve Three Cells Tail
variable {P X D : List Nat} {p : Nat} {s : Family} {b z : Int} {high : Bool}

theorem seven : Leaf 7 := leaf_seven
theorem eleven : Leaf 11 := by
  have m : 11 ∈ strip 7 4 := by rw [strip_segment (by decide)]; decide +kernel
  exact (usable_strip (by decide) m).1

theorem first_row (r : Restricted s b z high D) :
    bill plan (billRow s b z) [7,11] [] ≤ 4*(24 + spots D [7,11]*13) := by
  have a := rule_bound (S := []) (p := 7) r (by simp) (by simp) ⟨seven,by decide⟩
  have c := rule_bound (S := [7]) (p := 11) r (by simp) (by simp [seven]) ⟨eleven,by decide⟩
  have d := rule_bound (S := []) (p := 11) r (by simp) (by simp) ⟨eleven,by decide⟩
  have x : billRow s b z 7 [] ≤ if 7 ∈ D then 8 else 4 := by
    apply Nat.le_trans a
    apply Nat.le_trans (anti (Nat.zero_le _) _ _ _ _)
    by_cases h : 7 ∈ D
    · rw [if_pos h,decide_eq_true h]; cases high <;> decide +kernel
    rw [if_neg h,decide_eq_false h]; cases high <;> decide +kernel
  have y : billRow s b z 11 [7] ≤ if 11 ∈ D then 16 else 10 := by
    apply Nat.le_trans c
    apply Nat.le_trans (anti (Nat.zero_le _) _ _ _ _)
    by_cases h : 11 ∈ D
    · rw [if_pos h,decide_eq_true h]; cases high <;> decide +kernel
    rw [if_neg h,decide_eq_false h]; cases high <;> decide +kernel
  have l : billRow s b z 11 [] ≤ if 11 ∈ D then 4 else 0 := by
    apply Nat.le_trans d
    apply Nat.le_trans (anti (Nat.zero_le _) _ _ _ _)
    by_cases h : 11 ∈ D
    · rw [if_pos h,decide_eq_true h]; cases high <;> decide +kernel
    rw [if_neg h,decide_eq_false h]; cases high <;> decide +kernel
  simp only [bill,den,show plan 11 = 6 by decide,show plan 7 = 2 by decide,Nat.mul_one]
  by_cases a : 7 ∈ D <;> by_cases g : 11 ∈ D <;>
    simp [spots,a,g] at x y l ⊢ <;> omega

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

noncomputable def route := strip 11 262133
noncomputable def full := strip 5 262139

theorem order_full : full = [7,11]++route := by
  change strip 5 (6+262133) = _
  rw [strip_add,strip_segment (b := 5) (n := 6) (by decide)]
  rw [show segment 5 6 = [7,11] by decide +kernel]; rfl

theorem count_limit (r : Restricted s b z high D) :
    spots D [7,11]+spots D route ≤ if high then 1 else 2 := by
  rw [←r.size]
  have nx : ([7,11]++route).Nodup := order_full ▸ strip_nd 5 262139
  unfold spots
  rw [←List.length_append,←List.filter_append]
  exact slot_length (List.filter_sublist.nodup nx)
    (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)

theorem peak : meter128.peak ≤ 13*weight := by decide +kernel
theorem budget_ok (h : Bool) :
    bank h meter128+((24+(if h then 1 else 2)*13)*weight) ≤ 48*(296*10^34) := by
  cases h <;> decide +kernel

theorem prefix_sum (r : Restricted s b z high D) (run : scan route seed = meter128) :
    weight*bill plan (billRow s b z) full [] ≤ den plan full*(296*10^34) := by
  have px : ∀ i ∈ route, Usable i ∧ 11<i :=
    fun i m => ⟨usable_strip (a := 11) (by decide) m,(strip_mem.mp m).1⟩
  have dis : ∀ i ∈ route, i ∉ []++first := by
    intro i u
    have := (px i u).2
    simp [first]; omega
  have pr : ∀ i ∈ []++first, Leaf i := by simp [first,seven,eleven]
  have e := prefix_rows r (X := route) (P := []) (m := seed) (by decide) pr
    (fun _ _ _ m no => (no m).elim) (strip_nd _ _) px dis initial (by intro i h; contradiction)
    (by rw [run]; exact peak)
  simp only [List.nil_append,den,Nat.one_mul,budget,run] at e
  have f : bank high seed = 0 := by cases high <;> rfl
  rw [f,Nat.sub_zero] at e
  have k := bill_join (billRow s b z) [7,11] route []
  rw [mass,mass,List.append_nil,show [7,11].reverse=first from rfl] at k
  rw [order_full,k,den_append,show den plan [7,11] = 192 by decide +kernel,
    Nat.mul_add,Nat.mul_left_comm weight]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (first_row r))) e)
  have u := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right weight
    (Nat.add_le_add_left (Nat.mul_le_mul_right 13 (count_limit r)) 24)) (bank high meter128)) (budget_ok high)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (den plan route*4) u) (Nat.le_of_eq (by grind)))
  exact Nat.le_of_eq (by simp only [Nat.add_mul,Nat.mul_add]; ac_rfl)

end NDCSGeneral.Q3.Wide
