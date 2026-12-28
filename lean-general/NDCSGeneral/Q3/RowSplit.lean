import NDCSGeneral.Q3.PairLarge
import NDCSGeneral.Q3.CellCases

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Forward

variable {s : Family} {b r : Int} {q N : Nat} {X : Trials}

theorem avoid_order {w v τ : Nat → Nat} (hq : Leaf q) (one : ∀ n, ¬q ∣ n → w n ≤ v n)
    (a : Avoid q X) (S : Trials) (g : Avoid q S) :
    envelope τ w X S ≤ envelope τ v X S := by
  have cp (L : Trials) (h : Avoid q L) (p : Nat) (d : ¬q ∣ p) :
      capacity w L p ≤ capacity v L p := by
    induction L generalizing p with
    | nil => exact one p d
    | cons x L ih =>
      obtain ⟨hx,e⟩ := h x (by simp)
      specialize ih (fun _ m => h _ (List.mem_cons_of_mem x m))
      exact Nat.add_le_add (ih p d) (ih _ (miss_mul hq hx e d))
  induction X generalizing S with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    specialize ih (fun _ m => a _ (List.mem_cons_of_mem p m))
    obtain ⟨hp,e⟩ := a p (by simp)
    have u := cp S g p (fun d => e (leaf_eq hq hp d))
    have j : Avoid q (p::S) := by
      intro x m
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨hp,e⟩
      exact g _ h
    rw [envelope,envelope]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ u) _)) (Nat.mul_le_mul_left _ (ih _ j)))
      (Nat.mul_le_mul_left _ (ih _ g))

theorem away (perm : (q::X).Perm (primes 5 N)) : Avoid q X := by
  have miss := (List.nodup_cons.mp (perm.nodup_iff.mpr (primes_nodup _ _))).1
  intro p m
  have k := primes_mem.mp (perm.mem_iff.mp (List.mem_cons_of_mem _ m))
  exact ⟨⟨k.2.1,k.2.2.2⟩,by rintro rfl; contradiction⟩

theorem two_levels {τ w lo hi : Nat → Nat} (hq : Leaf q) (a : Avoid q X)
    (l : ∀ n, ¬q ∣ n → w n ≤ lo n)
    (u : ∀ n, ¬q ∣ n → capacity w [q] n ≤ hi n) :
    envelope τ w (q::X) [] ≤
    (2*w q-τ q)*den τ X + 2*envelope τ hi X [] + (2*q-τ q-2)*envelope τ lo X [] := by
  rw [envelope,capacity]
  have t := avoid_order (τ := τ) hq u a [] (by simp [Avoid])
  rw [←pack] at t
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ t))
    (Nat.mul_le_mul_left _ (avoid_order hq l a [] (by simp [Avoid])))

theorem five_split {τ lo hi : Nat → Nat} (cov : Covers s) (good : Good s b r)
    (lim : Bound s N) (perm : (5::X).Perm (primes 5 N)) (v : valid τ X)
    (pivot : mass4 s b r 5 ≤ 2)
    (l : ∀ n, ¬5 ∣ n → mass4 s b r n ≤ lo n)
    (u : ∀ n, ¬5 ∣ n → mass4 s b r (n*5) ≤ hi n) :
    3*den τ X ≤ 2*envelope τ lo X [] + envelope τ (fun n => lo n + hi n) X [] := by
  let σ (p : Nat) := if p = 5 then 4 else τ p
  have a := away perm
  have e : ∀ p ∈ X, σ p = τ p := fun p m => if_neg (Ne.symm (a p m).2)
  have h : σ 5 = 4 := rfl
  have vs : valid σ (5::X) := by
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · rw [h]; decide
    rw [e _ m]; exact v _ m
  have k := reordered cov good lim perm σ vs
  have g := two_levels (τ := σ) (hi := fun n => lo n + hi n) leaf5 a l
    (fun n d => Nat.add_le_add (l n d) (u n d))
  have f := Nat.le_trans k g
  obtain ⟨eq,x⟩ := envelope_order (v := lo) (fun _ => Nat.le_refl _) e []
  have y := (envelope_order (v := fun n => lo n + hi n) (fun _ => Nat.le_refl _) e []).2
  rw [den,h,eq,Nat.sub_eq_zero_of_le (by omega : 2*mass4 s b r 5 ≤ 4),Nat.zero_mul] at f
  omega

theorem pivot_two (loc : LocalData s b) (diff : s.a 15%3 ≠ r%3 ∨ s.a 30%3 ≠ r%3) :
    mass4 s b r 5 ≤ 2 := by
  have x : ¬Tagged s b r 1 5 :=
    fun t => loc.no2p 5 leaf5 t.2.2.1.1 (t.2.2.1.2.1 (by decide))
  have y : ¬Tagged s b r 3 5 :=
    fun t => diff.elim (fun d => d (t.2.1.2.2 (by decide))) (fun d => d (t.2.2.1.2.2 (by decide)))
  by_cases a : Tagged s b r 0 5 <;> by_cases c : Tagged s b r 2 5 <;>
    simp [mass4,copies,count,x,y,a,c]

end NDCSGeneral.Q3.Nine
