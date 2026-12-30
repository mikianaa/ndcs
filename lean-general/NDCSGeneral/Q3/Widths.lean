import NDCSGeneral.Q3.Cells
import NDCSGeneral.Q3.Capacity

namespace NDCSGeneral.Q3
open Classical

def digits : List Int := [0,1,2,3,4]

noncomputable def bit (P : Prop) : Nat := if P then 1 else 0

theorem count_bit (P : Int → Prop) (a : Int) (L : List Int) :
    Sieve.count L (fun c => P c ∧ c ≠ a) + Sieve.count L (fun c => P c ∧ c = a) =
    Sieve.count L P := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases e : c = a
    · subst c; by_cases p : P a <;> simp [Sieve.count,p] at ih ⊢ <;> omega
    by_cases p : P c <;> simp [Sieve.count,p,e] at ih ⊢ <;> omega

theorem digit_drop (P : Int → Prop) (Q : Prop) (a : Int) :
    Sieve.count digits (fun c => P c ∧ (Q → c % 5 ≠ a % 5)) + bit (Q ∧ P (a % 5)) =
      Sieve.count digits P := by
  by_cases h : Q
  · have eq : Sieve.count digits (fun c => P c ∧ c = a % 5) = bit (P (a % 5)) := by
      have m : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
      rcases m with e|e|e|e|e <;> rw [e] <;> unfold bit <;> split <;>
        simp [digits,Sieve.count, *]
    have he : Sieve.count digits (fun c => P c ∧ (Q → c % 5 ≠ a % 5)) =
        Sieve.count digits (fun c => P c ∧ c ≠ a % 5) := by
      have norm : ∀ c ∈ digits, c % 5 = c := by simp [digits]
      exact Nat.le_antisymm
        (count_local _ _ (fun c hc x => ⟨x.1,by rw [← norm c hc]; exact x.2 h⟩))
        (count_local _ _ (fun c hc x => ⟨x.1,fun _ => by rw [norm c hc]; exact x.2⟩))
    rw [he,show (Q ∧ P (a%5)) = P (a%5) by simp [h],← eq]
    exact count_bit P _ _
  simp [h,bit]

def shared (s : Family) (c : Int) :=
  c % 5 ≠ s.a 5 % 5 ∧ c % 5 ≠ s.a 10 % 5

def after15 (s : Family) (b r c : Int) :=
  shared s c ∧ (Slot s b r 3 5 → c % 5 ≠ s.a 15 % 5)

def lost15 (s : Family) (b r : Int) := Slot s b r 3 5 ∧ shared s (s.a 15 % 5)
def lost30 (s : Family) (b r : Int) := Slot s b r 6 5 ∧ after15 s b r (s.a 30 % 5)

noncomputable def width (s : Family) (b r : Int) := Sieve.count digits (Survives s b r)

variable {s : Family} {b r z : Int}

theorem shared_three (h : AtFive s b) : Sieve.count digits (shared s) = 3 := by
  have a := digit_drop (fun _ => True) True (s.a 5)
  have e : Sieve.count digits (fun _ => True) = 5 := by simp [digits,Sieve.count]
  rw [e] at a
  simp only [true_implies,true_and,bit,if_true] at a
  have d := digit_drop (fun c => c % 5 ≠ s.a 5 % 5) True (s.a 10)
  have ne := Ne.symm h.2.2.2
  simp only [true_implies,true_and,Int.emod_emod,bit,if_pos ne] at d
  unfold shared
  omega

theorem width_eq (h : AtFive s b) (hr : Row s r) :
    width s b r + bit (lost30 s b r) + bit (lost15 s b r) = 3 := by
  have a := digit_drop (shared s) (Slot s b r 3 5) (s.a 15)
  rw [shared_three h] at a
  have d := digit_drop (after15 s b r) (Slot s b r 6 5) (s.a 30)
  have eq : Survives s b r = (fun c => after15 s b r c ∧
      (Slot s b r 6 5 → c % 5 ≠ s.a 30 % 5)) := by
    funext c
    simp [Survives,hr,after15,shared,and_assoc]
  unfold width lost30 lost15
  rw [eq,d]
  exact a


theorem core_width (core : SixCore s b) (hr : Row s r) :
    width s b r + bit (s.a 30 % 3 = r % 3) + bit (s.a 15 % 3 = r % 3) = 3 := by
  have h15 := core.2.2.2.2.1
  have h30 := core.2.2.2.2.2.1
  have e15 : lost15 s b r ↔ s.a 15 % 3 = r % 3 := by
    refine ⟨fun h => h.1.2.2 (by decide),fun e => ⟨⟨h15.1,fun _ => by omega,fun _ => e⟩,?_⟩⟩
    simpa [shared] using h15.2.2.2
  have e30 : lost30 s b r ↔ s.a 30 % 3 = r % 3 := by
    refine ⟨fun h => h.1.2.2 (by decide),fun e =>
      ⟨⟨h30.1,fun _ => h30.2.1 (by decide),fun _ => e⟩,?_,?_⟩⟩
    · simpa [shared] using h30.2.2.2
    intro g
    have eq : s.a 15 % 3 = r % 3 := g.2.2 (by decide)
    rw [Int.emod_emod]
    exact Ne.symm (core.2.2.2.2.2.2.resolve_left (fun ne => ne (eq.trans e.symm)))
  rw [←e30,←e15]
  exact width_eq core.2.2.2.1 hr

theorem split_width (core : SixCore s b) (diff : s.a 15 % 3 ≠ s.a 30 % 3)
    (hr : Row s r) : width s b r = 2 := by
  have eq := core_width core hr
  rcases core_rows core diff hr with h|h
  · have n : s.a 30 % 3 ≠ r % 3 := fun e => diff (h.trans e.symm)
    simp [bit,h,n] at eq
    omega
  have n : s.a 15 % 3 ≠ r % 3 := fun e => diff (e.trans h.symm)
  simp [bit,h,n] at eq
  omega

theorem together_width (core : SixCore s b) (same : s.a 15 % 3 = s.a 30 % 3)
    (hr : Row s r) : width s b r = if s.a 15 % 3 = r % 3 then 1 else 3 := by
  have eq := core_width core hr
  rw [←same] at eq
  split <;> rename_i e <;> simp [bit,e] at eq <;> omega

theorem two_digits {P Q : Prop} (ne : r % 3 ≠ z % 3)
    (a : Int) (hp : P → a % 3 = r % 3) (hq : Q → a % 3 = z % 3) :
    bit P + bit Q ≤ 1 ∧ (bit P + bit Q = 1 ↔ P ∨ Q) := by
  have no : P → ¬Q := fun p q => ne ((hp p).symm.trans (hq q))
  by_cases p : P
  · simp [bit,p,no p]
  by_cases q : Q <;> simp [bit,p,q]

/-- Only genuine losses count. In particular a second prescription
of the very same cell never produces a four-cell residual. -/
theorem deletion_test (h : AtFive s b) (hr : Row s r) (hz : Row s z)
    (ne : r % 3 ≠ z % 3) : 4 ≤ width s b r + width s b z ∧
      (width s b r + width s b z = 4 ↔ Losses s b r z) := by
  have er := width_eq h hr
  have ez := width_eq h hz
  obtain ⟨la,ea⟩ := two_digits (P := lost15 s b r) (Q := lost15 s b z) ne (s.a 15)
    (fun g => g.1.2.2 (by decide)) (fun g => g.1.2.2 (by decide))
  obtain ⟨lb,eb⟩ := two_digits (P := lost30 s b r) (Q := lost30 s b z) ne (s.a 30)
    (fun g => g.1.2.2 (by decide)) (fun g => g.1.2.2 (by decide))
  refine ⟨by omega,?_⟩
  have e : width s b r + width s b z = 4 ↔
      (lost15 s b r ∨ lost15 s b z) ∧ (lost30 s b r ∨ lost30 s b z) := by
    rw [←ea,←eb]
    omega
  rw [e]
  have f (x : Int) : lost15 s b x ↔ s.mem 15 ∧ s.a 15 % 3 = x % 3 ∧
      s.a 15 % 5 ≠ s.a 5 % 5 ∧ s.a 15 % 5 ≠ s.a 10 % 5 := by
    simp [lost15,shared,Slot,and_assoc]
  have g (x : Int) : lost30 s b x ↔ s.mem 30 ∧ s.a 30 % 2 = b % 2 ∧ s.a 30 % 3 = x % 3 ∧
      s.a 30 % 5 ≠ s.a 5 % 5 ∧ s.a 30 % 5 ≠ s.a 10 % 5 ∧
      (s.mem 15 → s.a 15 % 3 = x % 3 → s.a 30 % 5 ≠ s.a 15 % 5) := by
    simp [lost30,after15,shared,Slot,and_assoc]
  rw [f,f,g,g]
  simp [Losses,Loss]
  clear er ez la lb ea eb e f g
  constructor
  · rintro ⟨a|a,d|d⟩ <;> grind
  grind (splits := 16)

end NDCSGeneral.Q3
