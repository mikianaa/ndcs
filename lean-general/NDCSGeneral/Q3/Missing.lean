import NDCSGeneral.Q3.Pass10
import NDCSGeneral.Q3.FullNet
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev trial := Ten.plan true
def earlyPrimes : Trials := [5,11,13,17,19,23]
def clear (M : Trials) (i : Nat) := ∀ q ∈ M, ¬q ∣ i
def outside (M X : Trials) := ∀ p ∈ X, p ∉ M
def atomsOnly (X : Trials) := ∀ p ∈ X, Leaf p

variable {p q c l n : Nat} {M X L : Trials} {w : Nat → Nat}

theorem fresh (a : atomsOnly M) (h : Leaf p) (m : p ∉ M) : clear M p :=
  fun q k d => m (leaf_eq (a q k) h d ▸ k)

theorem extend_clear (a : atomsOnly M) (h : Leaf p) (m : p ∉ M) (e : clear M n) :
    clear M (n*p) :=
  fun q k => miss_mul (a q k) h (by rintro rfl; contradiction) (e q k)

theorem missing_order (a : atomsOnly M) (b : atomsOnly X) (o : outside M X)
    (h : ∀ i, clear M i → w i ≤ c) :
    envelope trial w X [] ≤ envelope trial (fun _ => c) X [] := by
  induction X generalizing w c with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    have v := b p (by simp)
    have m := o p (by simp)
    have go {c : Nat} {w : Nat → Nat} := ih (c := c) (w := w) (fun _ k => b _ (List.mem_cons_of_mem _ k))
      (fun _ k => o _ (List.mem_cons_of_mem _ k))
    have u := go (w := capacity w [p]) (c := 2*c) (fun i e => by
      rw [Nat.two_mul]; exact Nat.add_le_add (h _ e) (h _ (extend_clear a v m e)))
    rw [←Forward.pack,List.nil_append] at u
    rw [envelope,capacity,envelope,capacity,twice]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right
      _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (h _ (fresh a v m))) _))
      (Nat.mul_le_mul_left _ u)) (Nat.mul_le_mul_left _ (go h))

def rawPrice (c : Nat) :=
  up (1000*(weight*Grid.value Deep.result.bins (samples320 c)+
    rate 0*c^3*Deep.result.st.cube)) (weight*weight)

def memoStep (k z : Nat) (g : Nat → Nat) (c : Nat) := if c=k then z else g c
theorem save_step {k z : Nat} {g : Nat → Nat} (a : rawPrice k = z) (b : g = rawPrice) :
    memoStep k z g = rawPrice := by
  subst g; funext c; unfold memoStep
  split
  · next h => subst c; exact a.symm
  rfl

theorem raw1 : rawPrice 1 = 1 := by decide +kernel
theorem raw2 : rawPrice 2 = 4 := by decide +kernel
theorem raw4 : rawPrice 4 = 40 := by decide +kernel
theorem raw5 : rawPrice 5 = 67 := by decide +kernel
theorem raw8 : rawPrice 8 = 445 := by decide +kernel
theorem raw9 : rawPrice 9 = 594 := by decide +kernel
theorem raw10 : rawPrice 10 = 745 := by decide +kernel
theorem raw16 : rawPrice 16 = 4069 := by decide +kernel
theorem raw18 : rawPrice 18 = 5312 := by decide +kernel
theorem raw19 : rawPrice 19 = 5936 := by decide +kernel
theorem raw20 : rawPrice 20 = 6562 := by decide +kernel
theorem raw32 : rawPrice 32 = 19447 := by decide +kernel
theorem raw36 : rawPrice 36 = 24062 := by decide +kernel
theorem raw38 : rawPrice 38 = 26383 := by decide +kernel
theorem raw39 : rawPrice 39 = 27547 := by decide +kernel
theorem raw40 : rawPrice 40 = 28714 := by decide +kernel
theorem raw64 : rawPrice 64 = 69138 := by decide +kernel
theorem raw72 : rawPrice 72 = 83555 := by decide +kernel
theorem raw76 : rawPrice 76 = 90851 := by decide +kernel
theorem raw78 : rawPrice 78 = 94522 := by decide +kernel
theorem raw79 : rawPrice 79 = 96362 := by decide +kernel
theorem raw80 : rawPrice 80 = 98207 := by decide +kernel
theorem raw128 : rawPrice 128 = 215883 := by decide +kernel
theorem raw144 : rawPrice 144 = 258717 := by decide +kernel
theorem raw152 : rawPrice 152 = 280694 := by decide +kernel
theorem raw156 : rawPrice 156 = 291828 := by decide +kernel
theorem raw158 : rawPrice 158 = 297431 := by decide +kernel
theorem raw159 : rawPrice 159 = 300242 := by decide +kernel
theorem raw160 : rawPrice 160 = 303060 := by decide +kernel
theorem raw256 : rawPrice 256 = 653704 := by decide +kernel
theorem raw288 : rawPrice 288 = 789620 := by decide +kernel
theorem raw304 : rawPrice 304 = 861379 := by decide +kernel
theorem raw312 : rawPrice 312 = 898259 := by decide +kernel
theorem raw316 : rawPrice 316 = 916953 := by decide +kernel
theorem raw318 : rawPrice 318 = 926365 := by decide +kernel
theorem raw319 : rawPrice 319 = 931087 := by decide +kernel
theorem raw320 : rawPrice 320 = 935820 := by decide +kernel
def lastPrice := memoStep 320 935820 (memoStep 319 931087 (memoStep 318 926365 (memoStep 316 916953 (memoStep 312 898259 (memoStep 304 861379 (memoStep 288 789620 (memoStep 256 653704 (memoStep 160 303060 (memoStep 159 300242 (memoStep 158 297431 (memoStep 156 291828 (memoStep 152 280694 (memoStep 144 258717 (memoStep 128 215883 (memoStep 80 98207 (memoStep 79 96362 (memoStep 78 94522 (memoStep 76 90851 (memoStep 72 83555 (memoStep 64 69138 (memoStep 40 28714 (memoStep 39 27547 (memoStep 38 26383 (memoStep 36 24062 (memoStep 32 19447 (memoStep 20 6562 (memoStep 19 5936 (memoStep 18 5312 (memoStep 16 4069 (memoStep 10 745 (memoStep 9 594 (memoStep 8 445 (memoStep 5 67 (memoStep 4 40 (memoStep 2 4 (memoStep 1 1 (rawPrice)))))))))))))))))))))))))))))))))))))
theorem memo_eq : lastPrice = rawPrice :=
  save_step raw320 (save_step raw319 (save_step raw318 (save_step raw316 (save_step raw312 (save_step raw304 (save_step raw288 (save_step raw256 (save_step raw160 (save_step raw159 (save_step raw158 (save_step raw156 (save_step raw152 (save_step raw144 (save_step raw128 (save_step raw80 (save_step raw79 (save_step raw78 (save_step raw76 (save_step raw72 (save_step raw64 (save_step raw40 (save_step raw39 (save_step raw38 (save_step raw36 (save_step raw32 (save_step raw20 (save_step raw19 (save_step raw18 (save_step raw16 (save_step raw10 (save_step raw9 (save_step raw8 (save_step raw5 (save_step raw4 (save_step raw2 (save_step raw1 (rfl)))))))))))))))))))))))))))))))))))))

theorem last_ok (n : Nat) (l : c ≤ 320) :
    Small trial (Deep.route ++ strip 262144 n) c (lastPrice c) := by
  have v : Small front (Deep.route ++ strip 262144 n) c (lastPrice c) := by
    apply shift_price
    apply long_price _ _ _ l
    rw [memo_eq,Nat.mul_comm (rawPrice _)]
    exact round_up _ _ (by decide)
  exact as_small (basic true v)

def cut (M : Trials) (p l : Nat) := if p ∈ M then 0 else l

def rateTree (M : Trials) (closed : Bool) : Trials → Nat → Nat → Nat
  | [],c,l => lastPrice (if closed then c-l else c)
  | p::L,c,l =>
    let d := 2*p-trial p
    up (1000*(2*(c-cut M p l)-trial p) +
      2*rateTree M closed L (2*c) (l+cut M p l) +
      (d-2)*rateTree M closed L c l) d

noncomputable def tailList (n : Nat) := Deep.route ++ strip 262144 n

theorem rate_ok {closed : Bool} (a : atomsOnly M) (b : atomsOnly (L++tailList n))
    (v : valid trial (L++tailList n)) (o : closed → outside M (tailList n))
    (size : 2^L.length*c ≤ 320)
    (wide : ∀ i, w i ≤ c) (miss : ∀ i, clear M i → w i+l ≤ c) :
    1000*envelope trial w (L++tailList n) [] ≤ rateTree M closed L c l * den trial (L++tailList n) := by
  induction L generalizing w c l with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.one_mul,rateTree] at *
    cases closed
    · exact lift_small (K := []) (last_ok n size) w wide (by simp)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (missing_order (c := c-l) a b (o rfl)
      (fun i h => Nat.le_sub_of_add_le (miss i h)))) (last_ok n (by omega))
  | cons p L ih =>
    rw [List.cons_append] at b v ⊢
    have hp := b p (by simp)
    have hpv := v p (by simp)
    have sz : 2^L.length*(2*c) ≤ 320 := by
      rwa [List.length_cons,Nat.pow_succ,Nat.mul_assoc] at size
    have go {c l : Nat} {w : Nat → Nat} := ih (c := c) (l := l) (w := w) (fun _ k => b _ (List.mem_cons_of_mem _ k)) (valid_cons v)
    have z := go (l := l) (show 2^L.length*c ≤ 320 by
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) sz) wide miss
    have bound (i : Nat) : capacity w [p] i ≤ 2*c := by
      rw [Nat.two_mul]; exact Nat.add_le_add (wide _) (wide _)
    have bound' (i : Nat) (hi : clear M i) : capacity w [p] i + (l+cut M p l) ≤ 2*c := by
      change w i + w (i*p) + _ ≤ _
      rw [Nat.add_add_add_comm,Nat.two_mul]
      apply Nat.add_le_add (miss i hi)
      unfold cut; split
      · simpa using wide (i*p)
      exact miss _ (extend_clear a hp ‹_› hi)
    have u := go (l := l+cut M p l) sz bound bound'
    rw [←Forward.pack,List.nil_append] at u
    have x : w p ≤ c-cut M p l := by
      unfold cut; split
      · exact wide p
      exact Nat.le_sub_of_add_le (miss p (fresh a hp ‹_›))
    have f := Nat.mul_le_mul_right (den trial (L++tailList n))
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 x) (trial p))
    rw [envelope,capacity,den,Nat.mul_add,Nat.mul_add 1000,Nat.mul_left_comm 1000 2,
      Nat.mul_left_comm 1000 (2*p-trial p-2)]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ f)
      (Nat.mul_le_mul_left 2 u)) (Nat.mul_le_mul_left _ z))
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul,←Nat.mul_assoc,←Nat.add_mul,
      ←Nat.mul_assoc,Nat.mul_comm (rateTree _ _ _ _ _),rateTree]
    exact Nat.mul_le_mul_right _ (round_up _ _ (by omega))

end NDCSGeneral.Q3.Eleven
