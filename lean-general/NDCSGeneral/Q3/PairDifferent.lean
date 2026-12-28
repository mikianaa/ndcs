import NDCSGeneral.Q3.MarkElim
import NDCSGeneral.Q3.RowPayment

namespace NDCSGeneral.Q3.Nine
open Sieve DP Three Cells Forward
set_option maxHeartbeats 2200000
variable {s : Family} {b r z : Int}

noncomputable def bonus (n : Nat) := bit (¬Leaf n)

theorem rows (ne : z%3 ≠ r%3) :
    Cells.tab (fees (fun _ => 1) (high s z (fun _ => 1))) +
    Cells.tab (fees (fun n => 1+bonus n) (high s r (fun n => 1+bonus n))) ≤
    Cells.tab (byCount sixFee) := by
  rw [←tab_plus]
  apply tab_mono
  intro p hp S _
  obtain ⟨a,d,c⟩ := pool_caps s ne p S
  have e := omit_pivot (p := p) (f := bonus) (fun _ => bit_le _) (by simp [bonus,bit,hp]) S
  have j := six_hinges (x := 0) (y := capacity bonus S p) (by simpa using e) a d c (schedule p)
  unfold high
  simp only [fees,charge,cap_add (fun _ => 1) (pool s z),
    cap_add (fun n => 1+bonus n) (pool s r),cap_add (fun _ => 1) bonus,
    constant_cap,Nat.mul_one,byCount,sixFee]
  simp only [Nat.add_zero] at j
  omega

theorem second_off (h : LastRow s b r) (eq : s.a 30%3 = r%3)
    (cov : Covers s) (n : Nat) (d : ¬5 ∣ n) : mass4 s b r n ≤ 1+bonus n := by
  have c : Slot s b r 6 5 :=
    ⟨h.pair.2.2.1,fun _ => h.pair.2.2.2.1,fun _ => eq⟩
  have a : ¬Tagged s b r 1 n := fun t => d (h.through n t.1 t.2.2.1)
  have no (g : Ordinary n) (v : Slot s b r 3 n) : False :=
    d (c_singleton h.loc.clean leaf5 c g (.inr v))
  have y : ¬Tagged s b r 3 n := fun t => no t.1 t.2.1
  by_cases l : Leaf n
  · have t : ¬Tagged s b r 2 n := by
      intro m
      have pivot : mass4 s b (s.a 15) 5 ≤ 2 :=
        pivot_two h.loc (.inr (fun e => h.diff (e.symm.trans eq)))
      exact no_mark cov h.loc h.pair pivot l (by rintro rfl; exact d (Nat.dvd_refl _))
        (m.2.resolve_left (no m.1))
    by_cases u : Tagged s b r 0 n <;> simp [mass4,copies,count,a,y,t,u]
  by_cases u : Tagged s b r 0 n <;> by_cases v : Tagged s b r 2 n <;>
    simp [mass4,copies,count,a,y,u,v,bonus,bit,l]

theorem different (s : Family) (b r : Int) (h : LastRow s b r)
    (eq : s.a 30%3 = r%3) : ¬Covers s := by
  intro cov
  have pivot : mass4 s b (s.a 15) 5 ≤ 2 :=
    pivot_two h.loc (.inr (fun e => h.diff (e.symm.trans eq)))
  have x := row_pay (f := fun _ => 1) cov (pair_good h.loc h.pair) pivot
    (pair_through h.loc.clean h.pair) (fun _ => Nat.le_succ _)
  have y := row_pay (f := fun i => 1+bonus i) cov h.good (pivot_two h.loc (.inl h.diff))
    (second_off h eq cov) (fun i => Nat.add_le_add_left (bit_le _) 1)
  exact tab_contradiction x y (rows h.diff) (tab_upper cells_done.1 six_cap).1 rest_margin.1

end NDCSGeneral.Q3.Nine
