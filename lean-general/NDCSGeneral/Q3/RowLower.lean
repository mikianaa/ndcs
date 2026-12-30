import NDCSGeneral.Q3.RoleFit
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {w : Nat → Nat} {s : Family} {b r : Int} {z : Nat}

noncomputable def rowFee (w : Nat → Nat) (p : Nat) (S : Trials) := 2*capacity w S p-schedule p

def thrice (F : Nat → Test) (p : Nat) (S : Trials) := F p S + F p S + F p S

def beyond := up (rate 0*4^3*snap128.cube) weight

theorem last_data :
    Bounds schedule span.reverse weight lastBin snap128 ∧
    weight*mass schedule beginList.reverse (bill schedule (byCount maxFee) endList) ≤
      den schedule beginList * den schedule endList * endTotal := by
  obtain ⟨⟨z,u⟩,v⟩ := runs
  have h := (prefix_bound (g := maxFee) (c := 4) (initial (τ := schedule)
    (W := weight) (k := lastBin)) (valid_schedule 4 16380) (fun p _ j _ => max_cap p j)).2
  rw [List.append_nil,show run schedule maxFee lastBin 4 (strip 4 16380) _ = _ from u] at h
  have a := prefix_bound (g := maxFee) (c := 4) h (valid_schedule 16384 245760)
    (fun p _ j _ => max_cap p j)
  rw [den_reverse,show run schedule maxFee lastBin 4 (strip 16384 245760) _ = _ from v] at a
  rw [←List.reverse_append,←strip_add] at a
  exact ⟨a.2,a.1⟩

theorem cancel_middle {H D W E V T A : Nat} (nz : 0 < D)
    (x : H*D*T ≤ W*(D*A+V)) (hi : W*V ≤ H*D*E) : H*(T-E) ≤ W*A := by
  apply Nat.le_of_mul_le_mul_right _ nz
  rw [Nat.mul_sub,Nat.sub_mul]
  apply Nat.sub_le_of_le_add
  grind

theorem cover_bill (cov : Covers s) (g : Good s b r) (cap : ∀ n, w n ≤ 4)
    (dom : ∀ n, mass4 s b r n ≤ w n) :
    den schedule beginList*(weight-beyond-endTotal) ≤
      weight * bill schedule (rowFee w) beginList [] := by
  obtain ⟨n,h⟩ := s.finite
  have lim : Bound s (4+(262140+n)) := fun i m => Nat.le_trans (h i m) (by omega)
  have eq : primes 5 (4+(262140+n)) = span++strip 262144 n := by
    have a : primes 5 4 = [] := by simp [primes,List.range_succ]
    rw [primes_strip,a,List.nil_append,strip_add]; rfl
  have v : valid schedule (span++strip 262144 n) := by
    have x := valid_schedule 4 (262140+n)
    rw [strip_add] at x; exact x
  have low := Nat.le_trans (reordered cov g lim (List.Perm.of_eq eq.symm) schedule v)
    (envelope_order dom (fun i _ => rfl) []).2
  have y := DP.split (τ := schedule) (w := w) span (strip 262144 n) []
  simp only [mass,List.append_nil] at y
  rw [den_append,y] at low
  have tail := with_tail last_data.1 (schedule_limit n) (by decide +kernel) cap
  rw [den_reverse] at tail
  have x := cancel_rest (den_pos (valid_schedule 262144 n)) low tail
  have e : span = beginList++endList := by
    unfold span beginList endList; rw [←strip_add]
  have j := bill_join (rowFee w) beginList endList []
  rw [mass,mass,List.append_nil] at j
  rw [as_bill] at x
  change den schedule span * (weight-beyond) ≤ weight * bill schedule (rowFee w) span [] at x
  rw [e,den_append,j] at x
  have hi : weight*mass schedule beginList.reverse (bill schedule (rowFee w) endList) ≤
      den schedule beginList * den schedule endList * endTotal := by
    apply Nat.le_trans _ last_data.2
    apply Nat.mul_le_mul_left
    apply mono
    intro S _
    apply bill_mono
    intro p _ R _
    have := capacity_limit cap R p
    unfold rowFee byCount maxFee; omega
  have nz : 0 < den schedule endList := den_pos (valid_schedule _ _)
  exact cancel_middle nz x hi

theorem contradiction3 (cov : Covers s) (g : Good s b r) (cap : ∀ n, w n ≤ 4)
    (dom : ∀ n, mass4 s b r n ≤ w n) (cost : Priced (thrice (rowFee w)) z)
    (lt : z < 3*(weight-beyond-endTotal)) : False := by
  have h := cover_bill cov g cap dom
  have a := Nat.mul_lt_mul_of_pos_left lt (show 0 < den schedule beginList from den_pos (valid_schedule _ _))
  unfold Priced thrice at cost
  rw [bill_add,bill_add,Nat.mul_add,Nat.mul_add] at cost
  rw [←Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc] at a
  omega

noncomputable def lists (A B C : ListAt) (n : Nat) :=
  1+indicator A n + indicator B n + indicator C n

theorem lists_max (A B C : ListAt) (n : Nat) : lists A B C n ≤ 4 := by
  have := bit_le (A n); have := bit_le (B n); have := bit_le (C n)
  unfold lists indicator; omega

theorem lists_cap (A B C : ListAt) (S : Trials) (p : Nat) :
    capacity (lists A B C) S p = 2^S.length +
      capacity (indicator A) S p + capacity (indicator B) S p + capacity (indicator C) S p := by
  unfold lists
  rw [cap_add (fun n => 1+indicator A n+indicator B n) (indicator C),
    cap_add (fun n => 1+indicator A n) (indicator B),cap_add (fun _ => 1) (indicator A),
    constant_cap,Nat.mul_one]

theorem price_three {A B C : ListAt} {i j k : Nat}
    (x : Priced (chargeU A) i) (y : Priced (chargeU B) j) (z : Priced (chargeU C) k) :
    Priced (thrice (rowFee (lists A B C))) (i+j+k) := by
  have a := pr_le (F := thrice (rowFee (lists A B C)))
    (G := fun p S => chargeU A p S + chargeU B p S + chargeU C p S) (by
      intro p _ S _
      simp only [thrice,rowFee,lists_cap,chargeU]; omega)
  rw [bill_add,bill_add] at a
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (den schedule beginList),Nat.mul_add (den schedule beginList)]
  exact Nat.add_le_add (Nat.add_le_add x y) z

end NDCSGeneral.Q3.Thirteen
