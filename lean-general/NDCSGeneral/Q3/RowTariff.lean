import NDCSGeneral.Q3.TwoRowsSeven
namespace NDCSGeneral.Q3.Twelve
open Sieve DP Three Forward Nine Ten Eleven
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

variable {i p n c k : Nat} {w : Nat → Nat} {S L : Trials}

theorem first_cut (a : ∀ i, w i ≤ c) (d : w i + k ≤ c) (S : Trials) :
    capacity w S i + k ≤ c*2^S.length := by
  induction S with
  | nil => simpa [capacity] using d
  | cons q S ih =>
    have := capacity_limit a S (i*q)
    rw [capacity,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem second_cut (a : ∀ i, w i ≤ c) (d : w i + k ≤ c)
    (e : ∀ q ∈ earlyPrimes, w (i*q) + 1 ≤ c) (m : S ⊆ earlyPrimes) :
    capacity w S i ≤ c*2^S.length - (S.length+k) := by
  suffices capacity w S i + (S.length+k) ≤ c*2^S.length from Nat.le_sub_of_add_le this
  induction S with
  | nil => simpa [capacity] using d
  | cons q S ih =>
    specialize ih (fun _ z => m (List.mem_cons_of_mem _ z))
    have := first_cut a (e _ (m (List.mem_cons_self ..))) S
    rw [capacity,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

def fare (x : Nat) := if x ≤ 320 then lastPrice x else 10000000

theorem fare_ok (n : Nat) (h : c ≤ 448) : Small trial (tailList n) c (fare c) := by
  unfold fare
  split
  · exact last_ok n ‹_›
  have a : Small trial (tailList n) 448 10000000 :=
    as_small (basic true (largeTariff n 448 10000000 (by decide +kernel)))
  exact lift_small (K := []) a _ (fun _ => h) (by simp)

def quote (c : Nat) (save : Bool) : Trials → Nat → Nat
  | [],j => fare (c*2^j - (if save then j+1 else 0))
  | p::L,j =>
    let d := 2*p-trial p
    let v := c*2^j - (if save then j+2 else 0)
    Eleven.up (1000*(2*v-trial p)+2*quote c save L (j+1)+(d-2)*quote c save L j) d

theorem quoted (n : Nat) (save : Bool) (wide : ∀ i, w i ≤ c)
    (scarce : save → Scarce w c) (m : S ⊆ earlyPrimes) (l : L ⊆ earlyPrimes)
    (size : S.length + L.length ≤ 6) (small : c ≤ 7) :
    1000*envelope trial w (L++tailList n) S ≤ quote c save L S.length * den trial (L++tailList n) := by
  have ok := (peel_legal n)
  have atoms : atomsOnly (tailList n) := fun i z => ok.1 _ (List.mem_append_right _ z)
  induction L generalizing S with
  | nil =>
    simp only [List.nil_append,quote]
    rw [show envelope trial w (tailList n) S =
        envelope trial (capacity w S) (tailList n) [] by rw [←Forward.pack,List.nil_append]]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (missing_order atoms_early atoms
      (only_early n (M := earlyPrimes) (fun _ z => z)) ?_)) (fare_ok _ ?_)
    · intro i h
      split
      · next b => exact second_cut wide ((scarce b).late i h) ((scarce b).mixed i h) m
      simpa using capacity_limit wide S i
    have j : 2^S.length ≤ 64 := Nat.pow_le_pow_right (by decide) (show S.length ≤ 6 by omega)
    exact Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul small j)
  | cons p L ih =>
    have mp := l (List.mem_cons_self ..)
    have ll : L ⊆ earlyPrimes := fun _ z => l (List.mem_cons_of_mem _ z)
    have ms : p::S ⊆ earlyPrimes := fun _ z =>
      (List.mem_cons.mp z).elim (by rintro rfl; exact mp) (fun a => m a)
    rw [List.length_cons] at size
    have u := ih ms ll (by simp; omega)
    have t := ih m ll (by omega)
    have y : capacity w S p ≤ c*2^S.length - (if save then S.length+2 else 0) := by
      split
      · next b => exact second_cut wide ((scarce b).single p (atoms_early p mp)) ((scarce b).two p mp) m
      simpa using capacity_limit wide S p
    have v := ok.2 p (List.mem_append_left _ mp)
    have f := Nat.mul_le_mul_right (den trial (L++tailList n))
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 y) (trial p))
    rw [List.cons_append,envelope,den,Nat.mul_add,Nat.mul_add 1000,Nat.mul_left_comm 1000 2,
      Nat.mul_left_comm 1000 (2*p-trial p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ f)
      (Nat.mul_le_mul_left 2 u)) (Nat.mul_le_mul_left _ t))
    rw [List.length_cons,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul,←Nat.mul_assoc,←Nat.add_mul,
      ←Nat.mul_assoc,Nat.mul_comm (quote _ _ _ _),quote]
    exact Nat.mul_le_mul_right _ (round_up _ _ (by omega))

theorem checked :
    quote 1 false earlyPrimes 0 = 33 ∧ quote 3 false earlyPrimes 0 = 1454 ∧
    quote 3 true earlyPrimes 0 = 350 ∧ quote 7 true earlyPrimes 0 = 5986 := by decide +kernel

end NDCSGeneral.Q3.Twelve
