import NDCSGeneral.Q3.NextBranch

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Twenty Pure Tail After
set_option maxHeartbeats 3800000

theorem peak_mix {a : Nat} {f g h : Vec → Nat}
    (mix : ∀ x ∈ options false, a*f x ≤ g x + h x) :
    a*peak f ≤ peak g + peak h := by
  rw [←peak_scale]
  exact peak_upper (fun x m => Nat.le_trans (mix x m)
    (Nat.add_le_add (peak_le g m) (peak_le h m)))

theorem mix_invoice (r w : Vec) (J B : Choice) (a : Nat) (f g h : ShapeFn)
    (mix : ∀ x, x ≤ 320 → a*f x ≤ g x + h x) :
    a*invoice r J w B f ≤ invoice r J w B g + invoice r J w B h := by
  unfold invoice groupPrice
  rw [←subsets_mul,←subsets_add]
  apply subsets_mono
  intro T R perm
  apply peak_mix; intro X ux
  apply peak_mix; intro Y uy
  apply peak_mix; intro Z uz
  apply peak_mix; intro S us
  unfold contribution
  rw [←vs_mul,←vs_add]
  apply vs_mono
  intro e he
  rw [Nat.mul_left_comm,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  rw [←skip_mul,←skip_add]
  apply skip_range
  intro i le
  have sz : T.length + R.length = 4 := by
    rw [←List.length_append,←perm.length_eq]; rfl
  have small (x : Vec) (m : x ∈ options false) : e x ≤ 5 := by
    have ⟨b,c,d,j⟩ := option_bound m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  have := small X ux; have := small Y uy; have := small Z uz; have := small S us
  have bound (x : Nat) (l : x ≤ 20) := mix (2^(T.length+i)*x)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : T.length+i ≤ 4)) l)
  simp only [Pure.bill,Pure.pool,Nat.mul_add,Nat.mul_left_comm a]
  have x := Nat.mul_le_mul_left ((e r-1)*(11-e (J 11)-1)-e (J 77)) (bound (e X) (by omega))
  have y := Nat.mul_le_mul_left (11-e (J 11)-1) (bound (e X+e Y) (by omega))
  have z := Nat.mul_le_mul_left (e r-1) (bound (e X+e Z) (by omega))
  have t := bound (e X+e Y+e Z+e S) (by omega)
  simp only [Nat.mul_add] at x y z t
  omega

def heights (Q : QuoteFn) (k : Nat) := Q (knot k)

def ConvexDown (F : Nat → Nat) :=
  (∀ k, 2*F (k+1) ≤ F k + F (k+2)) ∧ (∀ k, F k ≤ F 0) ∧ (∀ k, 320 ≤ k → F k = 0)

theorem exact_heights (r w : Vec) (J B : Choice) : ConvexDown (heights (invoice r J w B)) := by
  have m := mix_invoice r w J B
  unfold ConvexDown heights
  refine ⟨fun k => m 2 _ _ _ (by intro x _; unfold knot; omega),?_,?_⟩
  · intro k
    have u := m 2 (knot k) (knot 0) (knot 0) (by intro x _; unfold knot; omega)
    omega
  intro k l
  have u := m 3 (knot k) (knot k) (knot k) (by intro x _; unfold knot; omega)
  omega

def bend (F : Nat → Nat) (k : Nat) := F k + F (k+2) - 2*F (k+1)
def chords (F : Nat → Nat) : Nat → Curve
  | 0 => []
  | k+1 => (k+1,bend F k) :: chords F k

variable {F : Nat → Nat}

theorem high_zero (n j : Nat) (l : n ≤ j) : curve (chords F n) (knot j) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chords,curve,ih (by omega),knot,Nat.sub_eq_zero_of_le l,Nat.mul_zero]

theorem telescope (ok : ConvexDown F) (n j : Nat) (l : j ≤ n) :
    curve (chords F n) (knot j) + (n+1-j)*F n = F j + (n-j)*F (n+1) := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j; simp [curve,chords]
  | succ n ih =>
    by_cases e : j=n+1
    · subst j; rw [high_zero _ _ (Nat.le_refl _),Nat.sub_self]
      simp
    have g := ih (by omega)
    have d : bend F n + 2*F (n+1) = F n + F (n+2) := Nat.sub_add_cancel (ok.1 n)
    have p := congrArg (fun x => x*(n+1-j)) d
    rw [chords,curve,knot]
    rw [show n.succ+1-j=(n+1-j)+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [show n+1-j=n-j+1 by omega] at p g ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm (n-j)] at p g ⊢
    grind

def samples (F : Nat → Nat) := (List.range 320).map F

theorem sample_read (ok : ConvexDown F) (k : Nat) : read (samples F) k = F k := by
  by_cases h : k < 320
  · simp [DP.read,samples,h]
  rw [Deep.above (show (samples F).length = 320 by simp [samples]) (by omega),ok.2.2 k (by omega)]

theorem interpolate_exact (ok : ConvexDown F) (k : Nat) :
    curve (chords F 320) (knot k) = F k := by
  by_cases h : k ≤ 320
  · have e := telescope ok 320 k h
    rw [ok.2.2 320 (by decide),ok.2.2 321 (by decide)] at e
    simpa using e
  rw [high_zero _ _ (by omega),ok.2.2 k (by omega)]

def sum6 (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sum6 F k + 6*k*F k

theorem cubic_sum (ok : ConvexDown F) (n : Nat) :
    moment3 (chords F n) + (n+1)^3*F n = F 0 + sum6 F (n+1) + n^3*F (n+1) := by
  induction n with
  | zero => simp [chords,moment3,curve,sum6]
  | succ n ih =>
    have d : bend F n + 2*F (n+1) = F n + F (n+2) := Nat.sub_add_cancel (ok.1 n)
    have p := congrArg (fun x => x*(n+1)^3) d
    rw [chords,sum6,show moment3 ((n+1,bend F n)::chords F n) =
      bend F n*(n+1)^3 + moment3 (chords F n) from rfl]
    have w : (n+2)^3 + n^3 = 2*(n+1)^3 + 6*(n+1) := by grind
    have v := congrArg (fun x => x * F (n+1)) w
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (bend F n),
      Nat.mul_comm (F n),Nat.mul_comm (F (n+1)),Nat.mul_comm (F (n+2))] at p v ⊢
    simp only [Nat.add_assoc, show 1+1=2 from rfl] at *
    omega

theorem finish_moment (ok : ConvexDown F) (n : Nat) (a : F n = 0) (b : F (n+1) = 0) :
    moment3 (chords F n) = F 0 + sum6 F n := by
  have q := cubic_sum ok n
  rw [sum6,a,b] at q
  simpa only [Nat.mul_zero,Nat.add_zero] using q

theorem exact_moment (ok : ConvexDown F) :
    moment3 (chords F 320) = F 0 + sum6 F 320 := by
  exact finish_moment ok 320 (ok.2.2 _ (by decide)) (ok.2.2 _ (by decide))

end NDCSGeneral.Q3.Next
