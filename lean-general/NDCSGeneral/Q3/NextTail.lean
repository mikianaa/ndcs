import NDCSGeneral.Q3.FiniteQ3

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Tail
set_option maxHeartbeats 2600000

theorem band_valid (i : Nat) (hi : i < 480) : DP.ok i = true := by
  have get (n : Nat) (h : series 0 n = true) : i < n → DP.ok i = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [series,Bool.and_eq_true,Nat.zero_add] at h
      intro le
      by_cases e : i = n
      · subst i; exact h.2
      exact ih h.1 (by omega)
  exact get _ bands_pass hi

theorem remaining_bands (i j : Nat) (e : i+j=480) (n : Nat) :
    Limit sched (strip (endpoint i) (j*8192) ++
      strip 4194304 (2^(22+n)-4194304)) weight (rate i) := by
  induction j generalizing i with
  | zero =>
    have g : i=480 := by omega
    subst i
    rw [Nat.zero_mul, show strip (endpoint 480) 0 = [] by simp [strip],List.nil_append]
    exact
      final_segment n
  | succ j ih =>
    have eq : endpoint i + 8192 = endpoint (i+1) := by unfold endpoint; omega
    rw [show (j+1)*8192 = 8192+j*8192 by omega,strip_add,List.append_assoc,eq]
    exact band_step (by omega) (band_valid i (by omega)) (ih (i+1) (by omega))

theorem continuation (i n : Nat) (hi : i ≤ 480) :
    Limit sched (strip (endpoint i) n) weight (rate i) := by
  have bound (r : Nat) : 4194304+r ≤ 2^(22+r) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [←Nat.add_assoc 22,Nat.pow_succ]
      omega
  have h := remaining_bands i (480-i) (by omega) n
  have e : 4194304 = endpoint i + (480-i)*8192 := by unfold endpoint; omega
  let d := 2^(22+n)-4194304
  have k : strip 4194304 d = strip (endpoint i + (480-i)*8192) d :=
    congrArg (fun t => strip t d) e
  change Limit sched (strip (endpoint i) ((480-i)*8192) ++ strip 4194304 d) weight (rate i) at h
  rw [k,←strip_add] at h
  have := bound n
  have eq : (480-i)*8192+d = n+((480-i)*8192+d-n) := by unfold d; omega
  rw [eq,strip_add] at h
  exact shorten h (strip_valid _ _)

def policy (p : Nat) := if p ≤ 262144 then After.policy p
  else if p ≤ 1048576 then 2*p/3 else sched p

theorem legal (b n : Nat) : valid policy (strip b n) := by
  intro p m
  unfold policy
  split
  · exact After.valid_policy b n p m
  split
  · omega
  exact strip_valid b n p m

theorem at_twenty (n : Nat) : Limit policy (strip 1048576 n) weight 680507877009974745206245 := by
  intro w c cap S
  have same : ∀ p ∈ strip 1048576 n, policy p = sched p := by
    intro p m
    have := (strip_mem.mp m).1
    rw [policy,if_neg (by omega),if_neg (by omega)]
  obtain ⟨e,g⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  have h := continuation 96 n (by decide)
  rw [show rate 96 = 680507877009974745206245 by decide +kernel] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) (h w c cap S)

def scaleAt (p j : Nat) := Grid.hinge (2*2^j) (policy p)
def price (C : Curve) (p j : Nat) := curve C (scaleAt p j)
theorem continuation_price {R : Nat} (C : Curve) (X Y : Trials) (v : valid policy X)
    (tail : Limit policy Y weight R) :
    weight*thin policy (fun p j _ => price C p j) (X++Y) 0 1 ≤
    (weight*thin policy (fun p j _ => price C p j) X 0 1 + R*moment3 C*growth policy X)*den policy Y := by
  induction C with
  | nil =>
    have z (L : Trials) : thin policy (fun p j _ => price [] p j) L 0 1 = 0 := by
      have e := thin_linear (τ := policy) (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 L 0 1
      simp only [Nat.zero_mul,Nat.add_zero] at e
      exact e
    rw [z,Nat.mul_zero]; exact Nat.zero_le _
  | cons x C ih =>
    obtain ⟨k,a⟩ := x
    have h := thin_append (w := fun _ => k) v tail (fun _ => Nat.le_refl _) [] 1
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
    have eq (L : Trials) : thin policy (fun p j _ => price ((k,a)::C) p j) L 0 1 =
        a*thin policy (scaled policy (fun _ => k)) L 0 1 +
        thin policy (fun p j _ => price C p j) L 0 1 := by
      have e := thin_linear (τ := policy) (scaled policy (fun _ => k)) (fun p j _ => price C p j) a 1 L 0 1
      simp only [Nat.one_mul,price,curve,scaled,scaleAt,Grid.hinge,Nat.mul_assoc] at e ⊢
      exact e
    rw [eq,eq,Nat.mul_add,Nat.mul_left_comm weight a]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h) ih)
    rw [show moment3 ((k,a)::C) = a*k^3+moment3 C by rfl]
    exact Nat.le_of_eq (by grind)


theorem thin_keep (F : Score) (X Y : Trials) (j d : Nat) :
    thin policy F X j d * den policy Y ≤ thin policy F (X++Y) j d := by
  induction X generalizing j d with
  | nil => simp [thin]
  | cons p X ih =>
    rw [List.cons_append,thin,thin,den_append,Nat.add_mul,Nat.add_mul,Nat.add_mul,
      Nat.mul_assoc,Nat.mul_assoc (2*p-policy p-2)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (ih ..))
      (ih ..)) (Nat.mul_le_mul_left _ (ih ..))

theorem thin_plus (A B : Score) (Y : Trials) (j d : Nat) :
    thin policy (fun p i n => A p i n + B p i n) Y j d =
      thin policy A Y j d + thin policy B Y j d := by
  simpa only [Nat.one_mul] using thin_linear (τ := policy) A B 1 1 Y j d

theorem extend_limit {R : Nat} {Y Z : Trials} (ok : valid policy Y) (tail : Limit policy Z weight R)
    (A : Score) (C : Curve) (le : ∀ p j n, A p j n ≤ price C p j) :
    weight*thin policy A (Y++Z) 0 1 ≤
      (weight*thin policy A Y 0 1 + R*moment3 C*growth policy Y)*den policy Z := by
  let B : Score := fun p j n => price C p j - A p j n
  have eq (T : Trials) : thin policy (fun p j _ => price C p j) T 0 1 =
      thin policy A T 0 1 + thin policy B T 0 1 := by
    rw [←thin_plus]
    congr 1
    funext p j n
    exact (Nat.add_sub_of_le (le p j n)).symm
  have h := continuation_price C Y Z ok tail
  rw [eq,eq,Nat.mul_add,Nat.mul_add,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc weight (thin policy B Y 0 1)] at h
  have := Nat.mul_le_mul_left weight (thin_keep B Y Z 0 1)
  rw [Nat.add_mul]; omega


theorem priced (C : Curve) (F : Score) (le : ∀ p j n, F p j n ≤ price C p j) (m : Nat) :
    let X := strip 23 1048553
    let Y := strip 1048576 m
    weight * thin policy F (X++Y) 0 1 ≤
      (weight * thin policy F X 0 1 + 680507877009974745206245 * moment3 C *
        growth policy X) * den policy Y :=
  extend_limit (legal 23 1048553) (at_twenty m) F C le

end NDCSGeneral.Q3.Next
