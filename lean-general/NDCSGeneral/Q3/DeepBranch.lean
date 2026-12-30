import NDCSGeneral.Q3.DeepCost
import NDCSGeneral.Q3.DeepTrial
import NDCSGeneral.Q3.Pass08

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid Pure Tail After
open Twenty (incidences allocate rotations AllNeed)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def first : Trials := [13,17,19,23]
def schedule (B : Choice) : Schedules :=
  fun e p => if p ≤ 23 then e (B p) else Twenty.tenths policy p

def good (B : Choice) := ∀ e ∈ coords, ∀ p ∈ first, e (B p) + 10 ≤ 10*p

theorem front (M : Nat) : first ++ (route ++ strip 262144 M) =
    strip 11 (12+(262121+M)) := by
  have e : strip 11 12 = first := by rw [strip_segment (by decide)]; decide +kernel
  rw [strip_add,e,strip_add]; rfl

theorem laws {B : Choice} (h : good B) (M : Nat) :
    Common (schedule B) (route++strip 262144 M) ∧
    ∀ e ∈ coords, legal (schedule B e) (strip 11 (12+(262121+M))) := by
  have out (p : Nat) (m : p ∈ route++strip 262144 M) :
      23 < p ∧ policy p + 2 ≤ 2*p := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨(strip_mem.mp a).1,valid_policy _ _ _ a⟩
    have := (strip_mem.mp a).1
    exact ⟨by omega,valid_policy _ _ _ a⟩
  refine ⟨fun _ _ _ m => if_neg (Nat.not_le_of_gt (out _ m).1),?_⟩
  intro e he p m
  rw [←front] at m
  rcases List.mem_append.mp m with a|a
  · have l : p ≤ 23 := by simp [first] at a; omega
    rw [schedule,if_pos l]
    exact h e he p a
  obtain ⟨u,v⟩ := out p a
  rw [schedule,if_neg (by omega)]
  unfold Twenty.tenths; omega

/-- With these four singletons observed, the rest of the padded choices
are no longer needed to state the comparison. -/
def earlyCost (r w : Vec) (J B : Choice) :=
  early r w J J (schedule B) first []

theorem early_eq (r w : Vec) (F G B : Choice) :
    early r w F G (schedule B) first [] = earlyCost r w (allocate F G) B := by
  simp only [earlyCost,first,early,allocate,mid_self]

def invoice (r : Vec) (J : Choice) (w : Vec) (B : Choice) :=
  groupPrice r (J 11) (J 77) w (schedule B) first.reverse

def needed (r : Vec) (J : Choice) (w : Vec) (B : Choice) :=
  Twenty.target r (J 11) (J 77) (weightAt w (schedule B) first) - earlyCost r w J B

def Account (r : Vec) (J : Choice) (D : Book) (t n : Nat) :=
  ∀ w B, good B → ∀ U C, Shape U → Fits C U →
    (∀ k, k < 320 → invoice r J w B (knot k) ≤ curve C (knot k)) →
    weight * (weight*needed r J w B + receipts (invoice r J w B) C D t (segment 23 n)) ≤
      weight * value result.bins U + rate 0 * moment3 C * result.st.cube

variable {r : Vec} {F G : Choice} {M : Nat}
theorem account (hf : Allowed false F) (hg : Allowed false G)
    (h : Weighted r F G M) {D : Book} {t m n : Nat}
    (le : n ≤ 262121) (ok : validBook D t m (segment 23 n) []) :
    Account r (allocate F G) D t n := by
  intro w B v U C sh fit cap
  obtain ⟨cm,leg⟩ := laws v M
  have z := reduced h (by omega) leg _ (front M) cm w
  have law : later r w F G (schedule B) first.reverse =
      fun p j n => chargeAt r w F G (schedule B) first.reverse n (After.scaleAt p j) :=
    funext fun p => funext fun j => funext fun n => law_eq ..
  rw [law,early_eq] at z
  apply normal (charge_positive hf hg r w (schedule B) first.reverse)
    (fun _ cv => price_max hf hg _ _ _ _ cv) cap le ok sh fit M
  unfold needed
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add'.mpr z

def DeepTest (r : Vec) (J : Choice) :=
  Account r J DeepTrialBook 4 156 ∧
    ∀ D t m n, n ≤ 262121 → validBook D t m (segment 23 n) [] → Account r J D t n

theorem test (hf : Allowed false F) (hg : Allowed false G)
    (h : AllNeed r F G M) : DeepTest r (allocate F G) := by
  have a := weighted hf hg (adaptive h)
  exact ⟨account hf hg a (by decide) DeepTrialCheck,fun _ _ _ _ => account hf hg a⟩

end NDCSGeneral.Q3.Deep
