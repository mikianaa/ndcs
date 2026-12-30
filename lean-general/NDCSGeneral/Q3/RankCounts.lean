import NDCSGeneral.Q3.RankShape

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b z : Int} {p q k : Nat} {D S : List Nat}

noncomputable def anyPoint (s : Family) (z : Int) (n : Nat) := if pool s z n = 2 then 0 else 1

theorem pool_count (s : Family) (z : Int) (S : List Nat) (p : Nat) :
    capacity (pool s z) S p ≤ 2*2^S.length + 2*capacity (anyPoint s z) S p := by
  have e : ∀ n, pool s z n ≤ 2 + 2*anyPoint s z n := by
    intro n; have := pool_lim s z n; unfold anyPoint; split <;> omega
  have h := capacity_order e S p
  rw [cap_add (fun _ => 2) (fun n => 2*anyPoint s z n),constant_cap,cap_mul,Nat.mul_comm _ 2] at h
  exact h

theorem rank_mono {i l j t : Nat} (h : i ≤ l) :
    rankFee k t j l ≤ rankFee k t j i := by
  have := enough_mono h (k-1)
  have := Nat.pow_le_pow_right (by decide : 0<2) h
  simp only [rankFee]
  omega

theorem free_row (u : Rules s b z k D q) (hp : Leaf p) (np : p ∉ D)
    (ps : ∀ i ∈ S, Leaf i) :
    row s b z 2 p S ≤ rankFee k (schedule p) S.length (freeN D S) := by
  have zero (L : List Nat) (sl : L.Sublist S) (e : ∀ i ∈ L, i ∉ D) :
      more s b z (L.foldl Nat.mul p) = 0 ∧ anyPoint s z (L.foldl Nat.mul p) = 0 := by
    have a : Avoid D (L.foldl Nat.mul p) := by
      intro i mi dv
      have l := u.leaves i mi
      rcases leaf_fold l (fun r h => ps _ (sl.subset h)) dv with d|m
      · exact np (leaf_eq l hp d ▸ mi)
      exact e i m mi
    exact ⟨(u.zero _ a).1,if_pos (u.zero _ a).2⟩
  have x := trimmed (more s b z) S D p (k-1) (fun _ => bit_le _)
    (fun L sl l => by
      have n : ¬Extra s b z (L.foldl Nat.mul p) :=
        fun h => u.high ⟨p,L,hp,fun r m => ps r (sl.subset m),l,h⟩
      exact if_neg n) (fun L sl e => (zero L sl e).1)
  have y := trimmed (anyPoint s z) S D p 0 (by intro n; unfold anyPoint; split <;> decide)
    (by intros; omega) (fun L sl e => (zero L sl e).2)
  rw [enough_zero,enough_zero] at y
  have := pool_count s z S p
  simp only [row,rankFee]
  omega

theorem mark_row (u : Rules s b z k D q) (hp : Usable p) (hk : 2 ≤ k)
    (ps : ∀ i ∈ S, Leaf i) :
    row s b z 2 p S ≤ rankFee k (schedule p) S.length 0 + if p=q then 4 else 0 := by
  have x := more_bound u.high hp.1 S ps
  have y := capacity_limit (pool_lim s z) S p
  have j : 0 < (2:Nat)^S.length := Nat.pow_pos (by decide)
  have e : enough 0 (k-1) = 0 := by rw [enough,if_neg (by omega)]
  simp only [row,rankFee,e,Nat.sub_zero,Nat.pow_zero]
  split
  · omega
  next ne =>
    have a := omit_pivot (f := anyPoint s z) (p := p) (by intro n; unfold anyPoint; split <;> decide)
      (if_pos (u.only p hp ne)) S
    have := pool_count s z S p
    omega

def priceD (D : List Nat) (k p : Nat) (S : List Nat) :=
  rankFee k (schedule p) S.length (freeN D S)

def extra4 (q p : Nat) (_ : List Nat) := if p=q then 4 else 0

def rankedPay (D : List Nat) (k p : Nat) :=
  if p ∈ D then earlyRank k p else priceD D k p

theorem ranked_bound (u : Rules s b z k D q) (hk : 2 ≤ k) (hp : Usable p)
    (ps : ∀ i ∈ S, Leaf i) :
    row s b z 2 p S ≤ rankedPay D k p S + extra4 q p S := by
  unfold rankedPay
  split
  · exact mark_row u hp hk ps
  next m => exact Nat.le_trans (free_row u hp.1 m ps) (Nat.le_add_right ..)

end NDCSGeneral.Q3.Cells
