import NDCSGeneral.Q3.SingleRate

namespace NDCSGeneral.Q3.Ten
open DP Sieve Three Forward Nine
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

variable {s : Family} {r z : Int} {X K : Trials} {τ w : Nat → Nat}
    {p q k l a b c f N : Nat}

structure Counts (w : Nat → Nat) (p q : Nat) (K : Trials) (k a b c f : Nat) : Prop where
  atP : w p + k ≤ p
  atQ : w q ≤ 2
  both : w (q*p) ≤ f
  off : ∀ i, ¬p ∣ i → ¬q ∣ i → w i ≤ a
  cut : ∀ i ∈ K, ¬p ∣ i → ¬q ∣ i → w i < a
  left : ∀ i, ¬q ∣ i → w i ≤ b
  right : ∀ i, ¬p ∣ i → w i ≤ c
  bound : ∀ i, w i ≤ 4

def dropAt (p : Nat) (w : Nat → Nat) (i : Nat) := if p ∣ i then 0 else w i

theorem off_rate {i : Nat}
    (rate : Rate τ X K a i) (lo : ∀ n, ¬q ∣ n → w n ≤ a)
    (cut : ∀ n ∈ K, ¬q ∣ n → w n < a) (pos : 0 < a) :
    1000 * envelope τ (dropAt q w) X [] ≤ i * den τ X := by
  apply rate
  · intro n; unfold dropAt; split
    · exact Nat.zero_le _
    exact lo n ‹_›
  intro n m; unfold dropAt; split
  · exact pos
  exact cut n m ‹_›

theorem rate_algebra {d e g x y i j u v : Nat}
    (pd : 0 < d) (ex : 1000*e ≤ i*d) (gx : 1000*g ≤ j*d)
    (xx : 1000*x ≤ u*d) (yx : 1000*y ≤ v*d)
    (cost : 1000*f+(k-1)*((l-1)*i+u)+(l-1)*j+v < 1000*(k*l)) :
    (k-1)*(0*d+2*x+2*(l-1)*e) + (2*f*d+2*y+2*(l-1)*g) < k*(2*l*d) := by
  have h := Nat.mul_lt_mul_of_pos_right cost pd
  have m := Nat.mul_le_mul_left (k-1) (Nat.mul_le_mul_left (l-1) ex)
  have n := Nat.mul_le_mul_left (l-1) gx
  have o := Nat.mul_le_mul_left (k-1) xx
  grind

theorem split_price (cov : Covers s) (good : Good s z r)
    (lim : Bound s N) (perm : (p::q::X).Perm (primes 5 N)) (val : valid τ X)
    (hp : Leaf p) (hq : Leaf q) (ne : p ≠ q)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (lq : l+2 ≤ q) (pa : 0 < a)
    (caps : Counts (mass4 s z r) p q K k a b c f)
    (price : Price τ X K k l a b c f) : False := by
  let σ := fun j => if j=q then 2*q-2*l else τ j
  have eq : σ q = 2*q-2*l := if_pos rfl
  have av := avoid_rest perm
  have same : ∀ j ∈ X, σ j = τ j := fun j m => if_neg (Ne.symm (av j m).2)
  have vs : valid σ (q::X) := by
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    rw [same _ m]; exact val j m
  let w := mass4 s z r
  let L := dropAt p w
  let H := dropAt p (capacity w [p])
  have pay := peel (lo := L) (hi := H) cov good lim perm vs hp hk caps.atP
    (fun i d => Nat.le_of_eq (if_neg d).symm) (fun i d => Nat.le_of_eq (if_neg d).symm)
  have atL : L q ≤ 2 := by
    unfold L dropAt; split
    · decide
    exact caps.atQ
  have atH : H q ≤ 2+f := by
    unfold H dropAt; split
    · exact Nat.zero_le _
    exact Nat.add_le_add caps.atQ caps.both
  have low (i : Nat) (d : ¬q ∣ i) : L i ≤ a ∧ (i ∈ K → L i < a) := by
    unfold L dropAt; split
    · exact ⟨Nat.zero_le _,fun _ => pa⟩
    exact ⟨caps.off i ‹_› d,fun m => caps.cut i m ‹_› d⟩
  have high (i : Nat) (d : ¬q ∣ i) : H i ≤ a+b ∧ (i ∈ K → H i < a+b) := by
    unfold H dropAt; split
    · exact ⟨Nat.zero_le _,fun _ => by omega⟩
    next u =>
      have g := caps.left _ (miss_mul hq hp ne.symm d)
      exact ⟨Nat.add_le_add (caps.off i u d) g,fun m => Nat.add_lt_add_of_lt_of_le (caps.cut i m u d) g⟩
  have small (i : Nat) : L i ≤ c := by
    unfold L dropAt; split
    · exact Nat.zero_le _
    exact caps.right i ‹_›
  have big (i : Nat) : H i ≤ c+4 := by
    unfold H dropAt; split
    · exact Nat.zero_le _
    exact Nat.add_le_add (caps.right i ‹_›) (caps.bound _)
  obtain ⟨i,j,u,v,ra,rb,rc,rd,cost⟩ := price
  have ex := off_rate (q := q) (w := L) (transfer same ra) (fun n d => (low n d).1)
    (fun n m d => (low n d).2 m) pa
  have gx := off_rate (q := q) (w := H) (transfer same rb) (fun n d => (high n d).1)
    (fun n m d => (high n d).2 m) (by omega)
  have xx := off_rate (q := q) (w := capacity L [q]) (transfer same rc)
    (fun n d => Nat.add_le_add (low n d).1 (small (n*q)))
    (fun n m d => Nat.add_lt_add_of_lt_of_le ((low n d).2 m) (small (n*q))) (by omega)
  have yx := off_rate (q := q) (w := capacity H [q]) (transfer same rd)
    (fun n d => Nat.add_le_add (high n d).1 (big (n*q)))
    (fun n m d => Nat.add_lt_add_of_lt_of_le ((high n d).2 m) (big (n*q))) (by omega)
  have first (F : Nat → Nat) (t : Nat) (a : 2*F q-σ q ≤ t) :
      envelope σ F (q::X) [] ≤ t * den σ X + 2*envelope σ (dropAt q (capacity F [q])) X [] +
        2*(l-1)*envelope σ (dropAt q F) X [] := by
    have m := two_levels (τ := σ) (w := F) (lo := dropAt q F) (hi := dropAt q (capacity F [q])) hq av
      (fun _ d => Nat.le_of_eq (if_neg d).symm) (fun _ d => Nat.le_of_eq (if_neg d).symm)
    rw [show 2*q-σ q-2=2*(l-1) by omega] at m
    exact Nat.le_trans m (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a)
      (Nat.le_refl _)) (Nat.le_refl _))
  rw [den,show 2*q-σ q=2*l by omega] at pay
  exact Nat.not_lt_of_ge (Nat.le_trans pay (Nat.add_le_add
    (Nat.mul_le_mul_left _ (first L 0 (by omega))) (first H (2*f) (by omega))))
    (rate_algebra (den_pos (valid_cons vs)) ex gx xx yx cost)

end NDCSGeneral.Q3.Ten
