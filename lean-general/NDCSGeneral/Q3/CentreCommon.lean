import NDCSGeneral.Q3.CentreSplit
import NDCSGeneral.Q3.PairDifferent

namespace NDCSGeneral.Q3.Nine
open Sieve DP Three Forward
open Cells (bit_le bit_mono)
set_option maxHeartbeats 2500000
variable {s : Family} {b z r : Int} {p : Nat}

theorem tags_two (s : Family) (b z : Int) (n : Nat) :
    mass4 s b z n ≤ 2+bit (Slot s b z 3 n)+bit (Slot s b z 6 n) := by
  let F := fun k => Tagged s b z k n
  have cons (k : Nat) (L : List Nat) :
      Sieve.count (k::L) F = bit (F k) + Sieve.count L F := by
    by_cases h : F k <;> simp [Sieve.count,h,bit,Nat.add_comm]
  let B := Slot s b z 3 n
  let C := Slot s b z 6 n
  have either (h : F 2) : B ∨ C := h.2
  have both (h : F 3) : B ∧ C := ⟨h.2.1,h.2.2.1⟩
  have y : bit (F 2) + bit (F 3) ≤ bit B + bit C := by
    unfold bit; split <;> split <;> split <;> split <;> grind
  change Sieve.count [0,1,2,3] F ≤ 2 + bit B + bit C
  simp only [cons,show Sieve.count [] F = 0 by rfl]
  have := bit_le (F 0)
  have := bit_le (F 1)
  omega

theorem tags_joint (s : Family) (b : Int) (ne : z%3 ≠ r%3) (n : Nat) :
    mass4 s b z n + mass4 s b r n ≤ 6 := by
  have u (j : Nat) (m : 3 ∣ j) : bit (Slot s b z j n) + bit (Slot s b r j n) ≤ 1 :=
    (two_digits ne (s.a (j*n)) (fun h => h.2.2 m) (fun h => h.2.2 m)).1
  have := u 3 (by decide)
  have := u 6 (by decide)
  have := tags_two s b z n
  have := tags_two s b r n
  omega

theorem same_envelopes {τ f g : Nat → Nat} (a : ∀ n, f n ≤ 5) (c : ∀ n, g n ≤ 5)
    (both : ∀ n, f n+g n ≤ 8) (X S : Trials) :
    envelope τ f X S + envelope τ g X S ≤
      envelope τ (fun _ => 3) X S + envelope τ (fun _ => 5) X S := by
  induction X generalizing S with
  | nil => simp [envelope]
  | cons p X ih =>
    have u := capacity_limit a S p
    have v := capacity_limit c S p
    have j := capacity_limit (w := fun n => f n + g n) both S p
    rw [cap_add] at j
    have k : (2*capacity f S p - τ p) + (2*capacity g S p - τ p) ≤
        (2*capacity (fun _ => 3) S p - τ p) + (2*capacity (fun _ => 5) S p - τ p) := by
      rw [constant_cap,constant_cap]; omega
    have x := Nat.mul_le_mul_right (den τ X) k
    have y := Nat.mul_le_mul_left (2*p-τ p-2) (ih S)
    rw [Nat.add_mul] at x
    rw [Nat.add_mul _ _ (den τ X)] at x
    rw [Nat.mul_add,Nat.mul_add (2*p-τ p-2)] at y
    have := ih (p::S)
    rw [envelope,envelope,envelope,envelope]
    omega

theorem shared_line (cl : Clean s) (ns : NoSix s) (ne : z%3 ≠ r%3)
    (hp : Leaf p) (h : Tagged s b z 2 p) (k : Tagged s b r 2 p) :
    Through s b z p ∧ ¬Tagged s b z 3 p := by
  have even : ∃ u, Slot s b u 6 p := by
    rcases h.2 with j|j
    · rcases k.2 with i|i
      · exact False.elim (ne ((j.2.2 (by decide)).symm.trans (i.2.2 (by decide))))
      exact ⟨r,i⟩
    exact ⟨z,j⟩
  constructor
  · obtain ⟨u,hu⟩ := even
    intro n d
    have gc : Nat.gcd p n = 1 := Atom.coprime ⟨hp.ordinary.1,hp.2⟩ d
    have x : ¬Tagged s b z 1 n := fun g => ac cl g.1 g.2.2.1 hu ((Nat.gcd_comm ..).trans gc)
    have y : ¬Tagged s b z 2 n := fun g => tagB_inter cl ns h g gc
    have j : ¬Tagged s b z 3 n := fun g => y (tagC_sub g)
    by_cases m : Tagged s b z 0 n <;> simp [mass4,copies,count,x,y,j,m]
  intro t
  rcases k.2 with u|u
  · exact ne ((t.2.1.2.2 (by decide)).symm.trans (u.2.2 (by decide)))
  exact ne ((t.2.2.1.2.2 (by decide)).symm.trans (u.2.2 (by decide)))

theorem pivot_c (nc : ¬Tagged s b z 3 p) : mass4 s b z p ≤ 3 := by
  by_cases x : Tagged s b z 0 p <;> by_cases y : Tagged s b z 1 p <;>
    by_cases j : Tagged s b z 2 p <;> simp [mass4,copies,count,x,y,j,nc]

theorem pivot_ac (nc : ¬Tagged s b z 3 p) (na : ¬Tagged s b z 1 p) :
    mass4 s b z p ≤ 2 := by
  by_cases x : Tagged s b z 0 p <;> by_cases y : Tagged s b z 2 p <;>
    simp [mass4,copies,count,x,y,nc,na]

theorem shared_five (cov : Covers s) (no : ¬AtFive s b) (ne : z%3 ≠ r%3)
    (g : Good s b z) (h : Good s b r) (u : Through s b z 5) (v : Through s b r 5)
    (i : ¬Tagged s b z 3 5) (j : ¬Tagged s b r 3 5) : False := by
  have x := row_pay (f := fun _ => 1) cov g (pivot_ac i (fun t => no (tagA_five.mp t)))
    u (fun _ => Nat.le_succ _)
  have y := row_pay (f := fun n => 1+bonus n) cov h (pivot_ac j (fun t => no (tagA_five.mp t)))
    (fun n m => Nat.le_trans (v n m) (Nat.le_add_right ..)) (fun _ => Nat.add_le_add_left (bit_le _) 1)
  exact Cells.tab_contradiction x y (rows ne) (Cells.tab_upper Cells.cells_done.1 Cells.six_cap).1
    Cells.rest_margin.1

end NDCSGeneral.Q3.Nine
