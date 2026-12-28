import NDCSGeneral.Q3.EraseRate
import NDCSGeneral.Q3.SevenDouble
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {p c a b : Nat} {w : Nat → Nat} {X : Trials}

def pilot (p i : Nat) := if i=p then 10 else trial i

theorem pilot_valid (hp : 29 ≤ p) (v : valid trial X) :
    valid (pilot p) (p::X) := by
  intro i m
  unfold pilot
  split
  · omega
  exact v i ((List.mem_cons.mp m).resolve_left ‹_›)

theorem pilot_step (out : p ∉ X) (h : w p ≤ 5)
    (a0 : 1000*envelope trial w X [] ≤ a*den trial X)
    (b0 : 1000*envelope trial (capacity w [p]) X [] ≤ b*den trial X) :
    1000*envelope (pilot p) w (p::X) [] ≤
      (2*b+(2*p-12)*a)*den (pilot p) X := by
  have e : ∀ q ∈ X, pilot p q = trial q := by
    intro q m
    exact if_neg (by rintro rfl; contradiction)
  obtain ⟨d,g⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) e []
  have j := (envelope_order (v := capacity w [p]) (fun _ => Nat.le_refl _) e []).2
  rw [envelope,capacity,show pilot p p = 10 by simp [pilot],show 2*w p-10=0 by omega,
    Nat.zero_mul,Nat.zero_add,show 2*p-10-2=2*p-12 by omega,d,
    show envelope (pilot p) w X [p] = envelope (pilot p) (capacity w [p]) X [] from
      Forward.pack _ _ [] [p] _,Nat.mul_add,Nat.mul_left_comm 1000 2,
    Nat.mul_left_comm 1000 (2*p-12),Nat.add_mul,Nat.mul_assoc 2 b,Nat.mul_assoc (2*p-12) a]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ j) b0))
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ g) a0))

theorem pilot_bound {u : Nat → Nat} {n : Nat} (hp : Leaf p) (m : p ∈ earlyPrimes++tailList n)
    (out : p ∉ (earlyPrimes++tailList n).erase p)
    (range : ∀ i, w i ≤ c) (h : w p ≤ 5)
    (e : ∀ i, ¬p ∣ i → w i ≤ u i)
    (f : 1000*envelope trial u (earlyPrimes++tailList n) [] ≤ a*den trial (earlyPrimes++tailList n))
    (g : Rate trial (earlyPrimes++tailList n) [] (2*c) b) :
    1000*envelope (pilot p) w (p::(earlyPrimes++tailList n).erase p) [] ≤
      (2*b+(2*p-12)*a)*den (pilot p) ((earlyPrimes++tailList n).erase p) := by
  obtain ⟨A,V⟩ := peel_legal n
  have k : ∀ i, capacity w [p] i ≤ 2*c := by
    intro i; rw [Nat.two_mul]; exact Nat.add_le_add (range _) (range _)
  exact pilot_step out h (erase_rate hp m V A out e f)
    (erase_rate hp m V A out (fun _ _ => Nat.le_refl _) (g _ k (by simp)))

end NDCSGeneral.Q3.Eleven
