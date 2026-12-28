import NDCSGeneral.Q3.CellBound

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three Classical

variable {s : Family} {b c d e r z : Int} {u : Nat}

def Extra (s : Family) (b r : Int) (u : Nat) :=
  Outside u ∧ Slot s b r 3 u

noncomputable def more (s : Family) (b r : Int) (u : Nat) := bit (Extra s b r u)

noncomputable def pool (s : Family) (r : Int) (u : Nat) :=
  2 + bit (s.mem (15*u) ∧ s.a (15*u)%3 = r%3) + bit (s.mem (30*u) ∧ s.a (30*u)%3 = r%3)

noncomputable def col (s : Family) (b r c : Int) (u : Nat) :=
  bit (CellUse s b r c 5 u) + bit (CellUse s b r c 10 u) +
  bit (CellUse s b r c 15 u) + bit (CellUse s b r c 30 u)

noncomputable def profile (s : Family) (b r c : Int) (u : Nat) :=
  1 + more s b r u + col s b r c u

theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> decide

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  unfold bit; split <;> split <;> simp_all

theorem single_use (s : Family) (b r c : Int) (u : Nat) :
    copies cellTags (CellUse s b r c) u ≤ profile s b r c u := by
  let V := fun j => CellUse s b r c j u
  have eq : copies cellTags (CellUse s b r c) u =
      bit (V 1) + bit (V 3) + col s b r c u := by
    have cons (k : Nat) (L : List Nat) :
        Sieve.count (k::L) V = bit (V k) + Sieve.count L V := by
      by_cases h : V k <;> simp [Sieve.count,h,bit,Nat.add_comm]
    change Sieve.count [1,3,5,10,15,30] V = _
    simp only [cons,show Sieve.count [] V = 0 by rfl,Nat.add_zero,col,V,Nat.add_assoc]
  rw [eq,profile]
  have sub : V 3 → Extra s b r u :=
    fun h => ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  exact Nat.add_le_add_right (Nat.add_le_add (bit_le _) (bit_mono sub)) _

theorem profile_cap (s : Family) (b r c : Int) (u : Nat) : profile s b r c u ≤ 6 :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (bit_le _))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (bit_le _) (bit_le _)) (bit_le _)) (bit_le _))

theorem digit_sum {P Q R G : Prop} (p : P → G) (q : Q → G) (r : R → G)
    (pq : P → Q → False) (pr : P → R → False) (qr : Q → R → False) :
    bit P + bit Q + bit R ≤ bit G := by
  by_cases a : P
  · simp [bit,a,p a,show ¬Q from pq a,show ¬R from pr a]
  by_cases b : Q
  · simp [bit,a,b,q b,show ¬R from qr b]
  simpa [bit,a,b] using bit_mono r

theorem columns (s : Family) (b r : Int) (cd : c%5 ≠ d%5)
    (ce : c%5 ≠ e%5) (de : d%5 ≠ e%5) (u : Nat) :
    col s b r c u + col s b r d u + col s b r e u ≤ pool s r u := by
  have h (j : Nat) (hj : 5 ∣ j) (P : Prop)
      (hp : ∀ x, CellUse s b r x j u → P) :
      bit (CellUse s b r c j u) + bit (CellUse s b r d j u) + bit (CellUse s b r e j u) ≤ bit P :=
    digit_sum (hp _) (hp _) (hp _) (fun a l => cd (cell_column_unique a l hj))
      (fun a l => ce (cell_column_unique a l hj)) (fun a l => de (cell_column_unique a l hj))
  have a := h 5 (by decide) True (fun _ _ => trivial)
  have l := h 10 (by decide) True (fun _ _ => trivial)
  have k := h 15 (by decide) (s.mem (15*u) ∧ s.a (15*u)%3=r%3) (fun _ g => ⟨g.2.2.1,g.2.2.2.2.1 (by decide)⟩)
  have m := h 30 (by decide) (s.mem (30*u) ∧ s.a (30*u)%3=r%3) (fun _ g => ⟨g.2.2.1,g.2.2.2.2.1 (by decide)⟩)
  have := bit_le True
  unfold col pool; omega

theorem pool_lim (s : Family) (r : Int) (u : Nat) : pool s r u ≤ 4 :=
  Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (bit_le _)) (bit_le _)

theorem pool_pair (s : Family) (ne : r%3 ≠ z%3) (u : Nat) :
    pool s r u + pool s z u ≤ 6 := by
  have h (a : Nat) := (two_digits (P := s.mem a ∧ s.a a%3=r%3) (Q := s.mem a ∧ s.a a%3=z%3) ne (s.a a) And.right And.right).1
  have := h (15*u); have := h (30*u)
  unfold pool; omega

theorem more_pair (s : Family) (b : Int) (ne : r%3 ≠ z%3) (u : Nat) :
    more s b r u + more s b z u ≤ 1 :=
  (two_digits ne (s.a (3*u)) (P := Extra s b r u) (Q := Extra s b z u)
    (fun h => h.2.2.2 (by decide)) (fun h => h.2.2.2 (by decide))).1

theorem strip_grid (n : Nat) : primes 7 (5+n) = strip 5 n := by
  have h := primes_strip 5 n
  have sm : primes 5 5 = [5] := by
    have e : Atom 5 := ⟨leaf5.ordinary.1,leaf5.2⟩
    simp [primes,List.range_succ,e]
  rw [sm,List.singleton_append] at h
  have e : (primes 5 (5+n)).filter (fun p => decide (7 ≤ p)) = primes 7 (5+n) := by
    unfold primes
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  rw [←e,h,List.filter_cons]
  have big : ∀ p ∈ strip 5 n, decide (7 ≤ p) = true := by
    intro p m
    have := (strip_mem.mp m).1
    have a := (strip_mem.mp m).2.2.2
    have ne : p ≠ 6 := by rintro rfl; exact absurd (a.2 2 (by decide)) (by decide)
    simp; omega
  simp [List.filter_eq_self.mpr big]

theorem cell_low (cov : Covers s) (cl : Clean s) (hb : Parity s b)
    (h : AtFive s b) (sur : Survives s b r c) {N : Nat} (lim : Bound s N)
    (hv : valid schedule (primes 7 N)) :
    den schedule (primes 7 N) ≤ envelope schedule (profile s b r c) (primes 7 N) [] := by
  apply Nat.le_trans (cell_charge cov cl hb h lim sur hv)
  apply Nat.le_trans (m := envelope schedule (copies cellTags (CellUse s b r c)) (primes 7 N) [])
  · apply price_envelope schedule _ (by simp) (primes_nodup _ _)
    · rintro ⟨j,n⟩ hi hu
      have ho : Outside n := hu.1
      exact ⟨hu,ho.1.2.1,fun _ hp hd => .inr (row5_support (entries_mem.mp hi).2 ho hp hd)⟩
    simpa using (show ∀ p ∈ primes 7 N, Atom p from fun _ m => (primes_mem.mp m).2.2)
  exact (envelope_order (single_use s b r c) (fun _ _ => rfl) []).2

noncomputable def hit (s : Family) (b r c : Int) (p : Nat) (S : List Nat) :=
  2*capacity (profile s b r c) S p-schedule p

def Paid (s : Family) (b : Int) :=
  ∀ r c, Survives s b r c → due ≤ weight*tab (hit s b r c)

theorem paid (bd : Bounds schedule front.reverse weight lastBin cell128)
    (cov : Covers s) (cl : Clean s) (hb : Parity s b) (h : AtFive s b) : Paid s b := by
  intro r c sur
  obtain ⟨N,lim⟩ := s.finite
  apply tab_lower bd (profile_cap s b r c) N
  have v : valid schedule (primes 7 (5+(262139+N))) := by
    rw [strip_grid]; exact valid_schedule _ _
  have l := cell_low cov cl hb h sur (fun n m => Nat.le_trans (lim n m) (by omega)) v
  rw [strip_grid,strip_add] at l
  exact l

end NDCSGeneral.Q3.Cells
