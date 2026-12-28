import NDCSGeneral.Q3.FurtherDP

namespace NDCSGeneral.Q3.Further
open DP Sieve Three Grid Blocked
open Classical
variable {p b n : Nat}

theorem trial_iff (le : p ≤ 1048576) : trial p = true ↔ 5 ≤ p ∧ Atom p := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨fun ⟨h,g⟩ => ⟨h,by omega,?_⟩,fun ⟨h,hp⟩ => ⟨h,above_fac hp (by omega)⟩⟩
  intro k hk
  by_cases e : k=1 ∨ k=p
  · exact e
  have kn := Nat.le_of_dvd (by omega : 0 < p) hk
  have kp := Nat.pos_of_dvd_of_pos hk (by omega)
  obtain ⟨m,hm⟩ := hk
  have mp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m k) (by omega)
  have ml : m < p := by
    have z := Nat.mul_lt_mul_of_pos_right (by omega : 1 < k) mp
    rw [Nat.one_mul,←hm] at z
    exact z
  have dis (r : Nat) (hr : 1 < r) (dr : r ∣ p) (lr : r < p) : 1024 < r := by
    apply Nat.lt_of_not_ge
    intro lt
    have z := Nat.dvd_gcd dr (fac_dvd (by omega : 0 < r) (show r ≤ min (p-1) 1024 by omega))
    rw [g] at z
    exact Nat.ne_of_gt hr (Nat.eq_one_of_dvd_one z)
  have l := dis k (by omega) (by rw [hm]; exact Nat.dvd_mul_right ..) (by omega)
  have lm := dis m (by by_cases me : m=1; · rw [me,Nat.mul_one] at hm; omega
                       omega) (by rw [hm]; exact Nat.dvd_mul_left ..) ml
  have := Nat.mul_le_mul l lm
  omega

theorem strip_span20 (h : b+n ≤ 1048576) : strip b n = span20 b n := by
  unfold strip span20
  apply List.filter_congr
  intro p hp
  have := List.mem_range'.mp hp
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,trial_iff (by omega)])

theorem extend {b : Nat} (n : Nat) {u v : Bank} (lim : 262144+b+n ≤ 1048576)
    (h : walk (strip 262144 b) meter128 = u) (e : walk (span20 (262144+b) n) u = v) :
    walk (strip 262144 (b+n)) meter128 = v := by
  have join (X Y : List Nat) (m : Bank) : walk (X++Y) m = walk Y (walk X m) := by
    induction X generalizing m with
    | nil => rfl
    | cons p X ih => exact ih (tick p m)
  rw [strip_add,strip_span20 lim,join,h,e]


end NDCSGeneral.Q3.Further
