import NDCSGeneral.Q3.Pass11

namespace NDCSGeneral.Q3.Twelve
open Sieve DP Three Forward Nine Ten Eleven
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {s : Family} {b z r : Int} {i j p q n c : Nat} {w : Nat → Nat}

-- The second row can use at most the base, an odd ternary source and
-- an even ternary source away from 7. The last one needs two early primes.
noncomputable def other (s : Family) (b r : Int) (n : Nat) :=
  if 7 ∣ n then 1 else max 1 (mass4 s b r n)

structure Scarce (w : Nat → Nat) (c : Nat) : Prop where
  wide : ∀ i, w i ≤ c
  single : ∀ p, Leaf p → w p + 2 ≤ c
  two : ∀ p ∈ earlyPrimes, ∀ q ∈ earlyPrimes, w (p*q) + 1 ≤ c
  late : ∀ i, clear earlyPrimes i → w i + 1 ≤ c
  mixed : ∀ i, clear earlyPrimes i → ∀ p ∈ earlyPrimes, w (i*p) + 1 ≤ c

theorem atoms_early : atomsOnly earlyPrimes := by
  intro p m
  exact (peel_legal 0).1 p (List.mem_append_left _ m)

theorem only_one {i p : Nat} (h : ∀ q ∈ earlyPrimes, q ∣ i → q = p) :
    ¬strong (support i) := by
  intro a
  apply a.1
  left
  exact (sub_count (L := frontMarks (support i)) (mark_distinct ..) (M := [p]) (fun {q} m =>
    List.mem_singleton.mpr (h q (front_mem.mp m).1 (supported.mp (front_mem.mp m).2).2.2))).1

theorem early_pair (mp : p ∈ earlyPrimes) (mq : q ∈ earlyPrimes) :
    ¬strong (support (p*q)) := by
  intro h
  have e : support (p*q) ⊆ [p,q] := by
    intro a m
    obtain ⟨_,ha,d⟩ := supported.mp m
    by_cases t : a = q
    · simp [t]
    have z := Classical.byContradiction (p := a ∣ p)
      (fun g => miss_mul ha (atoms_early q mq) t g d)
    simp [leaf_eq ha (atoms_early p mp) z]
  have a := h.2 (by
    intro j m
    have y := e m
    simp at y
    rcases y with rfl|rfl <;> assumption)
  have k := (sub_count (L := frontMarks (support (p*q))) (mark_distinct ..)
    (M := [p,q]) (fun {_} m => e (front_mem.mp m).2)).1
  simp only [List.length_cons,List.length_nil] at k
  omega

theorem other_floor (s : Family) (b r : Int) (i : Nat) : 1 ≤ other s b r i := by
  unfold other; split <;> omega

theorem other_upper (loc : LocalData s b) (pair : Pair s b 7) (bar : SevenBarrier s b)
    (six : Six s b r) : Scarce (other s b r) 3 := by
  have ban (n : Nat) (off : ¬7 ∣ n) : ¬Tagged s b r 1 n :=
    fun t => off (pair.through loc.clean t.1 t.2.2.1)
  have missing (n : Nat) (off : ¬7 ∣ n) (h : ¬strong (support n)) (o : Ordinary n) :
      ¬Slot s b r 6 n := fun x => h (bar.2 r n o x off).1
  have short (n : Nat) (h : ¬strong (support n)) : other s b r n + 1 ≤ 3 := by
    unfold other
    split
    · decide
    next off =>
      have y : ¬Tagged s b r 3 n := fun t => missing n off h t.1 t.2.2.1
      have m := pivot_ac y (ban n off)
      omega
  refine ⟨?_,?_,fun p m q k => short _ (early_pair m k),?_,?_⟩
  · intro n
    unfold other; split
    · decide
    next off =>
      have x := ban n off
      by_cases a : Tagged s b r 0 n <;> by_cases y : Tagged s b r 2 n <;>
        by_cases u : Tagged s b r 3 n <;> simp [mass4,copies,count,x,a,y,u]
  · intro p hp
    unfold other; split
    · decide
    next off =>
      have x := ban p off
      have y : ¬Tagged s b r 2 p := by
        intro t
        rcases t.2 with a|a
        · exact six.excludes loc.clean hp (.inr rfl) a.1 (a.2.2 (by decide))
        exact missing p off (only_one (p := p) (fun q m => leaf_eq (atoms_early q m) hp)) t.1 a
      have u : ¬Tagged s b r 3 p := fun t => y (tagC_sub t)
      by_cases a : Tagged s b r 0 p <;> simp [mass4,copies,count,x,a,y,u]
  · exact fun i h => short i (only_one (p := 5) (fun q m d => False.elim (h q m d)))
  intro i h p m
  apply short
  apply only_one (p := p)
  intro q k d
  exact Classical.byContradiction fun t => miss_mul (atoms_early q k) (atoms_early p m) t (h q k) d

theorem plus_four (h : Scarce w c) : Scarce (fun i => w i + 4) (c+4) := by
  refine ⟨fun i => Nat.add_le_add_right (h.wide i) 4,?_,?_,?_,?_⟩
  · intro p m; have := h.single p m; omega
  · intro p m q k; have := h.two p m q k; omega
  · intro i a; have := h.late i a; omega
  intro i a p m; have := h.mixed i a p m; omega

end NDCSGeneral.Q3.Twelve
