import NDCSGeneral.Q3.Capacity
import NDCSGeneral.Q3.Projection
import NDCSGeneral.Q3.Three

namespace NDCSGeneral.Q3
open Classical

theorem capacity_split {w a b c : Nat → Nat}
    (h : ∀ n, 3*w n ≤ a n + b n + c n) (S : List Nat) (d : Nat) :
    3*capacity w S d ≤ capacity a S d + capacity b S d + capacity c S d := by
  induction S generalizing d with
  | nil => exact h d
  | cons q S ih =>
    have := ih d
    have := ih (d*q)
    simp only [capacity]
    omega

theorem envelope_split {w a b c : Nat → Nat}
    (h : ∀ n, 3*w n ≤ a n + b n + c n) (τ : Nat → Nat) (qs S : List Nat) :
    3*envelope τ w qs S ≤ envelope τ a qs S + envelope τ b qs S + envelope τ c qs S := by
  induction qs generalizing S with
  | nil => exact Nat.le_refl _
  | cons p qs ih =>
    have stage : 3*(2*capacity w S p - τ p) ≤ (2*capacity a S p - τ p) +
        (2*capacity b S p - τ p) + (2*capacity c S p - τ p) := by
      have := capacity_split h S p
      omega
    have head := Nat.mul_le_mul_right (Sieve.den τ qs) stage
    rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul] at head
    have yes := ih (p::S)
    have no := Nat.mul_le_mul_left (2*p - τ p - 2) (ih S)
    rw [Nat.mul_left_comm _ 3,Nat.mul_add,Nat.mul_add] at no
    simp only [envelope]
    omega

noncomputable def oneList (U : Nat → Nat → Prop) (k n : Nat) :=
  1 + if U k n then 3 else 0

theorem four_split (U : Nat → Nat → Prop) (n : Nat) :
    3*copies [0,1,2,3] U n ≤ oneList U 1 n + oneList U 2 n + oneList U 3 n := by
  by_cases a : U 0 n <;> by_cases b : U 1 n <;> by_cases c : U 2 n <;>
    by_cases d : U 3 n <;> simp [copies,Sieve.count,oneList,a,b,c,d]

/-- Necessity of at least one large single-list price on schedule τ. -/
theorem p6_list_price {s : Family} {b r : Int} {N : Nat} (cov : Covers s)
    (good : Good s b r) (lim : Bound s N) {τ : Nat → Nat} (hv : Sieve.valid τ (primes 5 N)) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3) ∧
      Sieve.den τ (primes 5 N) ≤ envelope τ (oneList (Tagged s b r) k) (primes 5 N) [] := by
  have low := tag_charge cov good lim hv
  have up := charge_envelope (U := Tagged s b r) (tags := [0,1,2,3]) (N := N)
    (fun _ _ h => h.1) τ
  have split := envelope_split (four_split (Tagged s b r)) τ (primes 5 N) []
  by_cases h : Sieve.den τ (primes 5 N) ≤ envelope τ (oneList (Tagged s b r) 1) (primes 5 N) []
  · exact ⟨1,by decide,h⟩
  by_cases g : Sieve.den τ (primes 5 N) ≤ envelope τ (oneList (Tagged s b r) 2) (primes 5 N) []
  · exact ⟨2,by decide,g⟩
  exact ⟨3,by decide,by omega⟩

theorem p6_list_inter {s : Family} {b r : Int} {k t u : Nat} (cl : Clean s) (ns : NoSix s)
    (hk : k = 1 ∨ k = 2 ∨ k = 3) (h : Tagged s b r k t) (g : Tagged s b r k u) :
    ∃ p, Leaf p ∧ p ∣ t ∧ p ∣ u := by
  apply (support_meet h.1).mp
  rcases hk with rfl|rfl|rfl
  · exact tagAC_inter cl ns (.inl h) (.inl g)
  · exact tagB_inter cl ns h g
  exact tagB_inter cl ns (tagC_sub h) (tagC_sub g)

namespace Three

variable {U : Slots} {p n : Nat}

theorem copies_max (U : Slots) (n : Nat) : copies [1,3,6] U n ≤ 3 :=
  List.length_filter_le ..

theorem copies_two (h : ¬triple U n) : copies [1,3,6] U n ≤ 2 := by
  by_cases a : U 1 n <;> by_cases b : U 3 n <;> by_cases c : U 6 n <;>
    simp [copies,Sieve.count,triple,a,b,c] at h ⊢

theorem copies_one (h : ¬repeated U n) : copies [1,3,6] U n ≤ 1 := by
  by_cases a : U 1 n <;> by_cases b : U 3 n <;> by_cases c : U 6 n <;>
    simp [copies,Sieve.count,repeated,a,b,c] at h ⊢

theorem omit_empty (U : Slots) (S : List Nat) (d : Nat) :
    capacity (copies [1,3,6] U) S d + 3 ≤ 3*2^S.length + copies [1,3,6] U d := by
  induction S with
  | nil => simp [capacity,Nat.add_comm]
  | cons q S ih =>
    have := capacity_limit (copies_max U) S (d*q)
    rw [capacity,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

noncomputable def hits (U : Slots) (p : Nat) (S : List Nat) :=
  Sieve.count S (fun q => triple U (p*q))

/-- No singleton repeat. Restore one slot for each actual tripled pair.
This version uses all ranks and has no cutoff. -/
theorem sparse_count (h : ¬repeated U p) (S : List Nat) :
    capacity (copies [1,3,6] U) S p + 2 + S.length ≤ 3*2^S.length + hits U p S := by
  induction S with
  | nil => simpa [capacity,hits,Sieve.count] using (show copies [1,3,6] U p + 2 ≤ 3 by
      have := copies_one h; omega)
  | cons q S ih =>
    rw [capacity,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    have o := omit_empty U S (p*q)
    by_cases t : triple U (p*q)
    · have := copies_max U (p*q)
      have e : hits U p (q::S) = hits U p S + 1 := by simp [hits,Sieve.count,t]
      omega
    have := copies_two t
    have e : hits U p (q::S) = hits U p S := by simp [hits,Sieve.count,t]
    omega

theorem chord (x j k t : Nat) (hk : k ≤ j) :
    j*(2*(x+k)-t) ≤ (j-k)*(2*x-t) + k*(2*(x+j)-t) := by
  by_cases h : 2*(x+k) ≤ t
  · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]; exact Nat.zero_le _
  have hx : (2*x-t) + t ≥ 2*x := by omega
  have hy : (2*(x+j)-t) + t = 2*(x+j) := by omega
  have hz : (2*(x+k)-t) + t = 2*(x+k) := by omega
  have h1 := Nat.mul_le_mul_left (j-k) hx
  have h2 := congrArg (fun a => k*a) hy
  have h3 := congrArg (fun a => j*a) hz
  have h4 : j-k+k = j := by omega
  have h5 := congrArg (fun a => a*t) h4
  have h6 := congrArg (fun a => a*(2*x)) h4
  simp only [Nat.mul_add,Nat.add_mul] at h1 h2 h3 h5 h6
  rw [Nat.mul_left_comm k 2 j,Nat.mul_comm k j,← Nat.mul_left_comm j 2 k] at h2
  simp only [Nat.mul_add]
  omega

theorem sparse_price (h : ¬repeated U p) (S : List Nat) (t : Nat) :
    let j := S.length
    let x := 3*2^j - 2 - j
    let k := hits U p S
    j*(2*capacity (copies [1,3,6] U) S p-t) ≤
      (j-k)*(2*x-t) + k*(2*(x+j)-t) := by
  have k : hits U p S ≤ S.length := List.length_filter_le ..
  have c := sparse_count h S
  exact Nat.le_trans (Nat.mul_le_mul_left S.length (show
    2*capacity (copies [1,3,6] U) S p-t ≤ 2*(3*2^S.length - 2 - S.length + hits U p S)-t
    by omega)) (chord _ _ _ _ k)

end Three
end NDCSGeneral.Q3
