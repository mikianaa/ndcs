import NDCSGeneral.Q3.Pass12
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
variable {s : Family} {b r z : Int} {i n p q : Nat}

def BelowA (s : Family) (b : Int) (p : Nat) :=
  ∀ i, Tagged s b 0 1 i → p ∣ i

def BelowB (s : Family) (b r : Int) (q : Nat) :=
  ∀ i, Tagged s b r 2 i → q ∣ i

theorem off_only (u : BelowA s b 5) (d : ¬5 ∣ n) :
    mass4 s b r n ≤ baseRow s b r n := by
  have x : ¬Tagged s b r 1 n := fun t => d (u _ (tagA_row t))
  have a (v : Tagged s b r 2 n) : lower s b r false n ∨ lower s b r true n :=
    v.2.imp (fun y => ⟨⟨v.1,d⟩,y⟩) (fun y => ⟨⟨v.1,d⟩,y⟩)
  have c (v : Tagged s b r 3 n) : lower s b r false n ∧ lower s b r true n :=
    ⟨⟨⟨v.1,d⟩,v.2.1⟩,⟨⟨v.1,d⟩,v.2.2.1⟩⟩
  simp only [mass4,copies,count,baseRow,indicator,bit,List.filter_cons,decide_eq_true_eq]
  split <;> split <;> split <;> split <;> simp only [List.length_cons,List.filter_nil,List.length_nil] <;> grind

theorem grade_only (cl : Clean s) (none : NoOne (Tagged s b r 2)) (e : Bool) :
    ∃ k, Grade s b r e k := by
  have a : Tall (lower s b r e) 1 := by
    intro p L hp _ size x
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    cases e
    · exact none p hp ⟨hp.ordinary,.inl x.2⟩
    exact none p hp ⟨hp.ordinary,.inr x.2⟩
  have go (j i : Nat) (lo : 1 ≤ i) (eq : i+j=5) (h : Tall (lower s b r e) i) :
      ∃ k, Grade s b r e k := by
    induction j generalizing i with
    | zero => exact ⟨i,lo,by omega,h,by intro; omega⟩
    | succ j ih =>
      by_cases u : Tall (lower s b r e) (i+1)
      · exact ih (i+1) (by omega) (by omega) u
      exact ⟨i,lo,by omega,h,fun _ => marks cl u⟩
  exact go 4 1 (by decide) rfl a


theorem low_grades (cl : Clean s) (none : NoOne (Tagged s b r 2)) : ShortBill s b r := by
  obtain ⟨k,a⟩ := grade_only cl none false
  obtain ⟨h,c⟩ := grade_only cl none true
  rcases Nat.le_total k h with u|u
  · exact ordered_grades a c u
  exact ordered_grades c a u

theorem only_base (x : ¬Tagged s b r 1 n) (y : ¬Tagged s b r 2 n) : mass4 s b r n ≤ 1 := by
  have c : ¬Tagged s b r 3 n := fun t => y (tagC_sub t)
  by_cases e : Tagged s b r 0 n <;> simp [mass4,copies,count,x,y,c,e]

theorem force_b (cl : Clean s) (good : Good s b r) (na : ¬Tagged s b r 1 5)
    (u : BelowA s b 5) (cov : Covers s) : ∃ q, Leaf q ∧ Tagged s b r 2 q := by
  apply Classical.byContradiction
  intro fail
  have none : NoOne (Tagged s b r 2) := fun p hp x => fail ⟨p,hp,x⟩
  obtain ⟨m,hm⟩ := s.finite
  have lim : Bound s (5+(262139+m)) := fun i a => Nat.le_trans (hm i a) (by omega)
  have order : (5::(Cells.front++strip 262144 m)).Perm (primes 5 (5+(262139+m))) := by
    have e : primes 5 5 = [5] := by
      have h : Atom 5 := ⟨leaf5.ordinary.1,leaf5.2⟩
      simp [primes,List.range_succ,h]
    rw [primes_strip,e,strip_add]; exact .refl _
  have v : valid schedule (Cells.front++strip 262144 m) := by
    have h := valid_schedule 5 (262139+m)
    rw [strip_add] at h; exact h
  have one := only_base na (none 5 leaf5)
  have pay := Nine.peel (lo := baseRow s b r) (hi := combined s b r) (k := 4)
    cov good lim order v leaf5 (by decide) (by omega)
    (fun _ => off_only u) (fun i d => Nat.add_le_add (off_only u d) (raised_bound s b r i))
  have spl (w : Nat → Nat) := DP.split (τ := schedule) (w := w) Cells.front (strip 262144 m) []
  simp only [mass,List.append_nil] at spl
  rw [den_append,spl,spl] at pay
  have a := long_bill (low_grades cl none)
  rw [←cost_identity] at a
  exact cancel_bill front_positive (den_pos (valid_schedule 262144 m)) pay a
    (end_price (base_limit s b r) m) (end_price (w := combined s b r) (c := 7)
      (fun i => Nat.add_le_add (base_limit s b r i) (lift_limit s b r i)) m) empty_margin

theorem reverse_price (n : Nat) :
    Price (plan false) (11::13::17::19::23::(Deep.route ++ strip 262144 n)) [] 6 3 1 2 3 4 := by
  have h23_1 := charge_step (K := []) (p := 23) (z := 2) (basic false (unit1 n)) (basic false (unit2 n)) (by decide +kernel)
  have h23_2 := charge_step (K := []) (p := 23) (z := 7) (basic false (unit2 n)) (basic false (unit4 n)) (by decide +kernel)
  have h19_1 := charge_step (K := []) (p := 19) (z := 3) h23_1 h23_2 (by decide +kernel)
  have h23_4 := charge_step (K := []) (p := 23) (z := 67) (basic false (unit4 n)) (basic false (unit8 n)) (by decide +kernel)
  have h19_2 := charge_step (K := []) (p := 19) (z := 12) h23_2 h23_4 (by decide +kernel)
  have h17_1 := charge_step (K := []) (p := 17) (z := 4) h19_1 h19_2 (by decide +kernel)
  have h23_8 := charge_step (K := []) (p := 23) (z := 687) (basic false (unit8 n)) (basic false (unit16 n)) (by decide +kernel)
  have h19_4 := charge_step (K := []) (p := 19) (z := 112) h23_4 h23_8 (by decide +kernel)
  have h17_2 := charge_step (K := []) (p := 17) (z := 20) h19_2 h19_4 (by decide +kernel)
  have h13_1 := charge_step (K := []) (p := 13) (z := 6) h17_1 h17_2 (by decide +kernel)
  have h23_16 := charge_step (K := []) (p := 23) (z := 5628) (basic false (unit16 n)) (basic false (unit32 n)) (by decide +kernel)
  have h19_8 := charge_step (K := []) (p := 19) (z := 1255) h23_8 h23_16 (by decide +kernel)
  have h17_4 := charge_step (K := []) (p := 17) (z := 200) h19_4 h19_8 (by decide +kernel)
  have h13_2 := charge_step (K := []) (p := 13) (z := 40) h17_2 h17_4 (by decide +kernel)
  have h11_1 := charge_step (K := []) (p := 11) (z := 11) h13_1 h13_2 (by decide +kernel)
  have h23_3 := charge_step (K := []) (p := 23) (z := 23) (basic false (unit3 n)) (basic false (unit6 n)) (by decide +kernel)
  have h23_6 := charge_step (K := []) (p := 23) (z := 248) (basic false (unit6 n)) (basic false (unit12 n)) (by decide +kernel)
  have h19_3 := charge_step (K := []) (p := 19) (z := 40) h23_3 h23_6 (by decide +kernel)
  have h23_12 := charge_step (K := []) (p := 23) (z := 2461) (basic false (unit12 n)) (basic false (unit24 n)) (by decide +kernel)
  have h19_6 := charge_step (K := []) (p := 19) (z := 478) h23_6 h23_12 (by decide +kernel)
  have h17_3 := charge_step (K := []) (p := 17) (z := 74) h19_3 h19_6 (by decide +kernel)
  have h23_24 := charge_step (K := []) (p := 23) (z := 13481) (basic false (unit24 n)) (basic false (unit48 n)) (by decide +kernel)
  have h19_12 := charge_step (K := []) (p := 19) (z := 3749) h23_12 h23_24 (by decide +kernel)
  have h17_6 := charge_step (K := []) (p := 17) (z := 884) h19_6 h19_12 (by decide +kernel)
  have h13_3 := charge_step (K := []) (p := 13) (z := 164) h17_3 h17_6 (by decide +kernel)
  have h23_48 := charge_step (K := []) (p := 23) (z := 49972) (basic false (unit48 n)) (basic false (unit96 n)) (by decide +kernel)
  have h19_24 := charge_step (K := []) (p := 19) (z := 17445) h23_24 h23_48 (by decide +kernel)
  have h17_12 := charge_step (K := []) (p := 17) (z := 5418) h19_12 h19_24 (by decide +kernel)
  have h13_6 := charge_step (K := []) (p := 13) (z := 1610) h17_6 h17_12 (by decide +kernel)
  have h11_3 := charge_step (K := []) (p := 11) (z := 371) h13_3 h13_6 (by decide +kernel)
  have h23_32 := charge_step (K := []) (p := 23) (z := 24360) (basic false (unit32 n)) (basic false (unit64 n)) (by decide +kernel)
  have h19_16 := charge_step (K := []) (p := 19) (z := 7752) h23_16 h23_32 (by decide +kernel)
  have h17_8 := charge_step (K := []) (p := 17) (z := 2063) h19_8 h19_16 (by decide +kernel)
  have h13_4 := charge_step (K := []) (p := 13) (z := 407) h17_4 h17_8 (by decide +kernel)
  have h23_64 := charge_step (K := []) (p := 23) (z := 82655) (basic false (unit64 n)) (basic false (unit128 n)) (by decide +kernel)
  have h19_32 := charge_step (K := []) (p := 19) (z := 30453) h23_32 h23_64 (by decide +kernel)
  have h17_16 := charge_step (K := []) (p := 17) (z := 10422) h19_16 h19_32 (by decide +kernel)
  have h13_8 := charge_step (K := []) (p := 13) (z := 3437) h17_8 h17_16 (by decide +kernel)
  have h11_4 := charge_step (K := []) (p := 11) (z := 840) h13_4 h13_8 (by decide +kernel)
  have h23_10 := charge_step (K := []) (p := 23) (z := 1267) (basic false (unit10 n)) (basic false (unit20 n)) (by decide +kernel)
  have h23_20 := charge_step (K := []) (p := 23) (z := 8839) (basic false (unit20 n)) (basic false (unit40 n)) (by decide +kernel)
  have h19_10 := charge_step (K := []) (p := 19) (z := 2165) h23_10 h23_20 (by decide +kernel)
  have h23_40 := charge_step (K := []) (p := 23) (z := 35481) (basic false (unit40 n)) (basic false (unit80 n)) (by decide +kernel)
  have h19_20 := charge_step (K := []) (p := 19) (z := 11814) h23_20 h23_40 (by decide +kernel)
  have h17_10 := charge_step (K := []) (p := 17) (z := 3369) h19_10 h19_20 (by decide +kernel)
  have h23_80 := charge_step (K := []) (p := 23) (z := 116664) (basic false (unit80 n)) (basic false (unit160 n)) (by decide +kernel)
  have h19_40 := charge_step (K := []) (p := 19) (z := 43780) h23_40 h23_80 (by decide +kernel)
  have h17_20 := charge_step (K := []) (p := 17) (z := 15504) h19_20 h19_40 (by decide +kernel)
  have h13_10 := charge_step (K := []) (p := 13) (z := 5384) h17_10 h17_20 (by decide +kernel)
  have h23_160 := charge_step (K := []) (p := 23) (z := 355378) (basic false (unit160 n)) (basic false (unit320 n)) (by decide +kernel)
  have h19_80 := charge_step (K := []) (p := 19) (z := 139073) h23_80 h23_160 (by decide +kernel)
  have h17_40 := charge_step (K := []) (p := 17) (z := 53880) h19_40 h19_80 (by decide +kernel)
  have h13_20 := charge_step (K := []) (p := 13) (z := 21546) h17_20 h17_40 (by decide +kernel)
  have h11_10 := charge_step (K := []) (p := 11) (z := 8550) h13_10 h13_20 (by decide +kernel)
  exact ⟨_,_,_,_,h11_1,h11_3,h11_4,h11_10,by decide⟩

theorem reverse_small (cov : Covers s) (good : Good s b r)
    (c : Counts (mass4 s b r) 7 5 [] 6 1 2 3 4) : False := by
  obtain ⟨n,h⟩ := s.finite
  have lim : Bound s (11+(262133+n)) := fun i m => Nat.le_trans (h i m) (by omega)
  have a : (7::5::11::suffix n).Perm (primes 5 (11+(262133+n))) := by
    rw [first]; exact .swap _ _ _
  have v := plan_valid false n
  rw [first] at v
  have m := reverse_price n
  rw [←suffix_eq] at m
  exact split_price cov good lim a (valid_cons (valid_cons v)) Cells.leaf_seven leaf5
    (by decide) (by decide) (by decide) (by decide) (by decide) c m

end NDCSGeneral.Q3.Twelve
