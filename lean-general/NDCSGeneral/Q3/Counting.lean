import NDCSGeneral.Q3.Bands

namespace NDCSGeneral.Q3.DP
open Classical

variable {p q b n : Nat}

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem fac_dvd (hp : 0 < p) (le : p ≤ n) : p ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left ..)

theorem above_fac (hp : Atom p) (lt : n < p) : Nat.gcd p (fac n) = 1 := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    have h : ¬p ∣ n+1 := fun d => Nat.not_le_of_gt lt (Nat.le_of_dvd (Nat.succ_pos _) d)
    rw [fac,Nat.gcd_mul_right_right_of_gcd_eq_one (hp.coprime h)]
    exact ih (by omega)

theorem cancel_fac {x y : Nat} (h : Nat.gcd p x = 1) (d : p ∣ x*y) : p ∣ y := by
  have z := Nat.gcd_eq_left d
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one h] at z
  exact Nat.gcd_eq_left_iff_dvd.mp z

theorem candidate_iff (le : p ≤ 262144) : candidate p = true ↔ 5 ≤ p ∧ Atom p := by
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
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
  have dis (r : Nat) (hr : 1 < r) (dr : r ∣ p) (lr : r < p) : 512 < r := by
    apply Nat.lt_of_not_ge
    intro lt
    have z := Nat.dvd_gcd dr (fac_dvd (by omega : 0 < r) (show r ≤ min (p-1) 512 by omega))
    rw [g] at z
    exact Nat.ne_of_gt hr (Nat.eq_one_of_dvd_one z)
  have l := dis k (by omega) (by rw [hm]; exact Nat.dvd_mul_right ..) (by omega)
  have lm := dis m (by by_cases me : m=1; · rw [me,Nat.mul_one] at hm; omega
                       omega) (by rw [hm]; exact Nat.dvd_mul_left ..) ml
  have := Nat.mul_le_mul l lm
  omega

noncomputable def strip (b n : Nat) :=
  (List.range' (b+1) n).filter (fun p => decide (5 ≤ p ∧ Atom p))

theorem strip_mem : p ∈ strip b n ↔ b < p ∧ p ≤ b+n ∧ 5 ≤ p ∧ Atom p := by
  simp [strip,List.mem_range']
  constructor
  · rintro ⟨⟨i,hi,e⟩,ha⟩; exact ⟨by omega,by omega,ha⟩
  rintro ⟨h,l,ha⟩; exact ⟨⟨p-b-1,by omega,by omega⟩,ha⟩

theorem strip_nd (b n : Nat) : (strip b n).Nodup := by
  apply List.filter_sublist.nodup
  exact List.nodup_range' 1

theorem strip_add (b n m : Nat) : strip b (n+m) = strip b n ++ strip (b+n) m := by
  unfold strip
  rw [←List.range'_append_1,List.filter_append,show b+1+n=b+n+1 by omega]

theorem primes_strip (b n : Nat) : primes 5 (b+n) = primes 5 b ++ strip b n := by
  unfold primes strip
  rw [List.range_eq_range',List.range_eq_range',show b+n+1=b+1+n by omega,
    ←List.range'_append_1,List.filter_append,Nat.zero_add]

theorem strip_segment (h : b+n ≤ 262144) : strip b n = segment b n := by
  unfold strip segment
  apply List.filter_congr
  intro p hp
  have := List.mem_range'.mp hp
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,candidate_iff (by omega)])

theorem strip_count (hb : 512 ≤ b) (n : Nat) : (strip b n).length ≤ num b n := by
  induction n with
  | zero => simp [strip,num]
  | succ n ih =>
    rw [strip_add,List.length_append,num]
    apply Nat.add_le_add ih
    simp [strip]
    split
    · simp [List.filter_cons]; split <;> simp
    rename_i h
    simp [List.filter_cons]
    intro _ hp
    exact h (above_fac (by simpa [Nat.add_assoc] using hp : Atom (b+(n+1))) (by omega))

/-- Pascal recurrence in the two group sizes. -/
def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => ways a (b+1) + ways (a+1) b

theorem ways_bound (a b : Nat) : ways a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero => rw [ways]; exact Nat.pow_pos (by decide)
  | succ a ih =>
    induction b with
    | zero => rw [ways]; exact Nat.pow_pos (by decide)
    | succ b step =>
      rw [ways,show a+1+(b+1) = (a+1+b)+1 by omega,Nat.pow_succ,Nat.mul_two]
      have := ih (b+1)
      rw [show a+(b+1) = a+1+b by omega] at this
      exact Nat.add_le_add this step

theorem ways_fac (a b : Nat) : fac a * fac b * ways a b = fac (a+b) := by
  induction a generalizing b with
  | zero => simp [ways,fac]
  | succ a ih =>
    induction b with
    | zero => rw [ways]; simp [fac]
    | succ b step =>
      have h := ih (b+1)
      rw [show a+(b+1)=a+1+b by omega,fac.eq_2 b] at h
      rw [fac.eq_2 a] at step
      rw [ways,fac.eq_2 a,fac.eq_2 b,show a+1+(b+1) = (a+1+b)+1 by omega,fac.eq_2 (a+1+b)]
      calc
        _ = (a+1)*(fac a*((b+1)*fac b)*ways a (b+1)) +
            (b+1)*((a+1)*fac a*fac b*ways (a+1) b) := by grind
        _ = _ := by rw [h,step]; grind

theorem distinct_bound {X : List Nat} (nd : X.Nodup) (pr : ∀ p ∈ X, Atom p)
    (lo : ∀ p ∈ X, b < p) (pos : 0 < n) (d : ∀ p ∈ X, p ∣ n) : b^X.length ≤ n := by
  induction X generalizing n with
  | nil => simpa using pos
  | cons p X ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨m,rfl⟩ := d p (by simp)
    have mp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left ..) pos
    have hp := pr p (by simp)
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    refine Nat.mul_le_mul (Nat.le_of_lt (lo p (by simp)))
      (ih nd (fun q h => pr q (List.mem_cons_of_mem _ h))
        (fun q h => lo q (List.mem_cons_of_mem _ h)) mp ?_)
    intro q h
    have hq := pr q (List.mem_cons_of_mem _ h)
    have nq : ¬ q ∣ p := by
      intro dv
      have eq := (hp.2 q dv).resolve_left (Nat.ne_of_gt hq.1)
      exact np (eq ▸ h)
    exact cancel_fac (hq.coprime nq) (d _ (List.mem_cons_of_mem _ h))

theorem dyadic_count {l : Nat} (hl : 22 ≤ l) :
    11*(strip (2^l) (2^l)).length ≤ 2^l := by
  let m := 2^l
  have dvd (p : Nat) (h : p ∈ strip m m) : p ∣ ways m m := by
    obtain ⟨lt,le,_,hp⟩ := strip_mem.mp h
    have g := above_fac hp lt
    apply cancel_fac g
    apply cancel_fac g
    rw [←Nat.mul_assoc,ways_fac]
    exact fac_dvd (by omega) le
  have pos : 0 < ways m m := by
    have h := fac_pos (m+m)
    rw [←ways_fac] at h
    by_cases e : ways m m = 0
    · simp [e] at h
    omega
  have h := Nat.le_trans (distinct_bound (strip_nd m m)
    (fun _ h => (strip_mem.mp h).2.2.2) (fun _ h => (strip_mem.mp h).1) pos dvd) (ways_bound m m)
  change (2^l)^(strip m m).length ≤ 2^(m+m) at h
  rw [←Nat.pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  have := Nat.mul_le_mul_right (strip m m).length hl
  change 11*(strip m m).length ≤ m
  omega

end NDCSGeneral.Q3.DP
