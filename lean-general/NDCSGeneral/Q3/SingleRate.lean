import NDCSGeneral.Q3.Heavy

namespace NDCSGeneral.Q3.Ten
open DP Sieve Three Forward Nine
set_option maxHeartbeats 3000000

variable {X K : Trials} {σ τ w : Nat → Nat} {c z p a b : Nat}

def Rate (τ : Nat → Nat) (X K : Trials) (c z : Nat) :=
  ∀ w : Nat → Nat, (∀ n, w n ≤ c) → (∀ n ∈ K, w n < c) →
    1000 * envelope τ w X [] ≤ z * den τ X

theorem lift_small (s : Small τ X c z) : Rate τ X K c z := by
  intro w h _
  exact Nat.le_trans (Nat.mul_le_mul_left 1000 (envelope_order (σ := τ)
    (τ := τ) (X := X) (v := w) (w := fun _ => c) h (fun _ _ => rfl) []).2) s

theorem as_small (s : Rate τ X [] c z) : Small τ X c z :=
  s (fun _ => c) (fun _ => Nat.le_refl _) (by simp)

theorem transfer (e : ∀ p ∈ X, σ p = τ p) (s : Rate τ X K c z) : Rate σ X K c z := by
  intro w h u
  obtain ⟨d,g⟩ := envelope_order (X := X) (v := w) (fun _ => Nat.le_refl _) e []
  rw [d]
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) (s w h u)

theorem charge_step (x : Rate τ X K c a) (y : Rate τ X K (2*c) b)
    (h : 1000*(2*(c-(if p ∈ K then 1 else 0))-τ p)+2*b+(2*p-τ p-2)*a ≤ (2*p-τ p)*z) :
    Rate τ (p::X) K c z := by
  intro w bound cut
  have u := y (capacity w [p]) (fun n => by
    change w n + w (n*p) ≤ 2*c; have := bound n; have := bound (n*p); omega)
    (fun n m => by
      change w n + w (n*p) < 2*c; have := cut n m; have := bound (n*p); omega)
  rw [←pack,List.nil_append] at u
  have v := x w bound cut
  have t : w p ≤ c-(if p ∈ K then 1 else 0) := by split; exact Nat.le_sub_one_of_lt (cut _ ‹_›); exact bound p
  have f := Nat.mul_le_mul_right (den τ X) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 t) (τ p))
  rw [envelope,capacity,den,Nat.mul_add,Nat.mul_add 1000,Nat.mul_left_comm 1000 2,
    Nat.mul_left_comm 1000 (2*p-τ p-2)]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ f)
    (Nat.mul_le_mul_left 2 u)) (Nat.mul_le_mul_left _ v))
  simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (2*p-τ p) z,
    Nat.mul_left_comm (2*p-τ p) z] using Nat.mul_le_mul_right (den τ X) h

def plan (short : Bool) (p : Nat) :=
  if p ≤ 7 then 2 else if p ≤ 13 then (if short then 6 else 8)
  else if p ≤ 17 then 8 else if p ≤ 19 then 10 else if p ≤ 23 then (if short then 14 else 16)
  else front p

theorem plan_valid (short : Bool) (n : Nat) :
    valid (plan short) (primes 5 (11+(262133+n))) := by
  intro p m
  have h := (primes_mem.mp m).2.1
  have := legal n p m
  unfold plan; split <;> (repeat' first | split | omega)

theorem basic {n : Nat} (short : Bool)
    (h : Small front (Deep.route ++ strip 262144 n) c z) :
    Rate (plan short) (Deep.route ++ strip 262144 n) K c z := by
  apply transfer _ (lift_small h)
  intro p m
  have e : 23 < p := by
    rcases List.mem_append.mp m with u|u <;> have := (strip_mem.mp u).1 <;> omega
  simp only [plan,if_neg (by omega : ¬p ≤ 7),if_neg (by omega : ¬p ≤ 13),
    if_neg (by omega : ¬p ≤ 17),if_neg (by omega : ¬p ≤ 19),if_neg (by omega : ¬p ≤ 23)]

def Price (τ : Nat → Nat) (X K : Trials) (k l a b c f : Nat) :=
  ∃ i j u v, Rate τ X K a i ∧ Rate τ X K (a+b) j ∧
    Rate τ X K (a+c) u ∧ Rate τ X K (a+b+(c+4)) v ∧
    1000*f+(k-1)*((l-1)*i+u)+(l-1)*j+v < 1000*(k*l)

theorem suffix_eq (n : Nat) : suffix n = 13::17::19::23::(Deep.route ++ strip 262144 n) := by
  have k : strip 11 12 = [13,17,19,23] := by rw [strip_segment (by decide)]; decide +kernel
  unfold suffix
  rw [show 262133+n = 12+(262121+n) by omega,strip_add,k,strip_add]
  rfl

end NDCSGeneral.Q3.Ten
