import NDCSGeneral.Q3.Radial

namespace NDCSGeneral.Q3.DP
open Sieve Three

variable {U : Slots} {p q d : Nat} {S X : List Nat}

theorem miss_mul (hq : Leaf q) (hp : Leaf p) (ne : q ≠ p) (miss : ¬q ∣ d) : ¬q ∣ d*p := by
  rw [Nat.mul_comm]
  exact fun h => miss (cancel_fac (Atom.coprime ⟨hq.ordinary.1,hq.2⟩
    (fun dv => ne (leaf_eq hq hp dv))) h)

theorem through_count (hq : Leaf q) (all : ∀ n, repeated U n → q ∣ n)
    (nd : S.Nodup) (pr : ∀ r ∈ S, Leaf r) (miss : ¬q ∣ d) :
    capacity (copies [1,3,6] U) S d ≤ (if q ∈ S then 2 else 1)*2^S.length := by
  induction S generalizing d with
  | nil =>
    simpa [capacity] using copies_one (show ¬repeated U d from fun h => miss (all d h))
  | cons p S ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp nd
    have step {m : Nat} (h : ¬q ∣ m) := ih nd (fun r e => pr r (List.mem_cons_of_mem _ e)) h
    have a := step miss
    simp only [capacity,List.length_cons,Nat.pow_succ,List.mem_cons]
    by_cases e : q=p
    · subst p
      rw [if_neg np] at a
      have := capacity_limit (copies_max U) S (d*q)
      simp only [true_or,if_true]
      omega
    have b := step (miss_mul hq (pr p (by simp)) e miss)
    simp only [e,false_or]
    rw [←Nat.mul_assoc,Nat.mul_two]
    exact Nat.add_le_add a b

theorem through_regular (hq : Leaf q) (all : ∀ n, repeated U n → q ∣ n)
    (nd : S.Nodup) (pr : ∀ r ∈ S, Leaf r) (hp : Leaf p) (ne : p ≠ q) :
    2*capacity (copies [1,3,6] U) S p - sched p ≤ regular p S.length := by
  have b := through_count hq all nd pr (fun h : q ∣ p => ne (leaf_eq hq hp h).symm)
  have le : capacity (copies [1,3,6] U) S p ≤ 2*2^S.length := by
    split at b <;> omega
  unfold regular
  split
  · rename_i h
    have e := List.eq_nil_of_length_eq_zero h
    subst S
    simp at b
    omega
  split <;> omega

def centreFee (q p : Nat) (S : List Nat) :=
  (if 4096 < q then 24 else 2)*single q 1 p S

theorem centre_fit (hq : Leaf q) (all : ∀ n, repeated U n → q ∣ n) :
    Fit U q (centreFee q) := by
  intro p hp S nd pr
  have cap := capacity_limit (copies_max U) S p
  by_cases e : p=q
  · subst p
    simp only [centreFee,single,Nat.mul_one,if_true,model]
    by_cases late : 4096 < q
    · rw [if_pos late,if_neg (by omega : ¬ q ≤ 4096)]
      unfold lastBin base
      split <;> omega
    rw [if_neg late,if_pos (by omega : q ≤ 4096)]
    simp only [alt,if_true,heavy]
    omega
  have regularPrice := through_regular hq all nd pr hp e
  apply Nat.le_trans _ (Nat.le_add_right ..)
  unfold model
  split
  · simpa [alt,e] using regularPrice
  rename_i late
  split
  · exact Nat.le_trans regularPrice (reg_late (by omega))
  omega

theorem centre_d (h : 43 ≤ q) : 68 ≤ 2*q-sched q := by
  by_cases late : 4096 < q
  · have := (late_d late).2
    omega
  unfold sched
  rw [if_pos (by omega : q ≤ 262144),if_neg (by omega : ¬q<5),
    if_neg (by omega : ¬q<11),if_neg (by omega : ¬q<23)]
  by_cases s : q < 53
  · rw [if_pos s]; omega
  rw [if_neg s]
  by_cases t : q < 97
  · rw [if_pos t]; omega
  rw [if_neg t]
  by_cases u : q < 191
  · rw [if_pos u]; omega
  rw [if_neg u]
  by_cases v : q < 367
  · rw [if_pos v]; omega
  rw [if_neg v]
  by_cases w : q < 691
  · rw [if_pos w]; omega
  rw [if_neg w]
  by_cases x : q < 1301
  · rw [if_pos x]; omega
  rw [if_neg x]
  by_cases y : q < 2399
  · rw [if_pos y]; omega
  rw [if_neg y,if_pos (by omega : q<4253)]
  omega

theorem centre_price (large : 43 ≤ q) (nd : X.Nodup) (v : valid sched X) :
    2000*bill sched (centreFee q) X [] ≤ 118*den sched X := by
  have e (S : List Nat) : bill sched (centreFee q) X S =
      (if 4096 < q then 24 else 2)*bill sched (single q 1) X S := by
    clear nd v
    induction X generalizing S with
    | nil => simp [bill]
    | cons p X ih =>
      rw [bill,bill,ih,ih]
      unfold centreFee
      grind
  rw [e]
  have a := single_price (by decide : 0 < 1) (Nat.mul_one q) nd v
  split
  · rename_i h
    have := Nat.le_trans (Nat.mul_le_mul_right _ (late_d h).2) a
    omega
  have := Nat.le_trans (Nat.mul_le_mul_right _ (centre_d large)) a
  omega

theorem centre_margin :
    2000*(radialCost+remainder) + 118*weight < 2000*weight := by decide +kernel

theorem centre_exact (hq : Leaf q) (large : 43 ≤ q) (all : ∀ n, repeated U n → q ∣ n)
    (N : Nat) :
    envelope sched (copies [1,3,6] U) (primes 5 N) [] < den sched (primes 5 N) :=
  model_exact (centre_fit hq all) (fun _ => centre_price large) centre_margin N

end NDCSGeneral.Q3.DP
