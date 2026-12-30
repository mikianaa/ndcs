import NDCSGeneral.Q3.Leaves

namespace NDCSGeneral.Q3

/-- Any literal even source required on every available parity forces 2. -/
theorem force_two {s : Family} (d : Nat)
    (h : ∀ b, Parity s b → s.mem d ∧ s.a d % 2 = b % 2) :
    s.mem 2 ∧ s.mem d ∧ s.a d % 2 ≠ s.a 2 % 2 := by
  obtain ⟨hd,he⟩ := h (s.a 2 + 1) (fun _ => by omega)
  have hne : s.a d % 2 ≠ s.a 2 % 2 := by omega
  refine ⟨?_,hd,hne⟩
  apply Classical.byContradiction
  intro hn
  exact hne (h (s.a 2) (fun h2 => False.elim (hn h2))).2

def NoSix (s : Family) : Prop := ∀ x, ¬Hit s 6 x

/-- The surviving 5 digits exclude the original 5 and 10. -/
def AtFive (s : Family) (b : Int) : Prop :=
  s.mem 5 ∧ s.mem 10 ∧ s.a 10 % 2 = b % 2 ∧ s.a 5 % 5 ≠ s.a 10 % 5

def Loss (s : Family) (b r t : Int) (d : Nat) : Prop :=
  s.mem d ∧ (2 ∣ d → s.a d % 2 = b % 2) ∧
  (s.a d % 3 = r % 3 ∨ s.a d % 3 = t % 3) ∧
  s.a d % 5 ≠ s.a 5 % 5 ∧ s.a d % 5 ≠ s.a 10 % 5

def Losses (s : Family) (b r t : Int) : Prop :=
  Loss s b r t 15 ∧ Loss s b r t 30 ∧
    (s.a 15 % 3 ≠ s.a 30 % 3 ∨ s.a 15 % 5 ≠ s.a 30 % 5)

def AllLosses (s : Family) (b : Int) : Prop :=
  ∀ r t, Row s r → Row s t → r % 3 ≠ t % 3 → Losses s b r t

theorem force_three {s : Family} {b : Int} (h : AllLosses s b) : s.mem 3 := by
  apply Classical.byContradiction
  intro hn
  have hr (r) : Row s r := fun h3 => False.elim (hn h3)
  let v := s.a 15
  have he := (h (v+1) (v+2) (hr _) (hr _) (by omega)).1.2.2.1
  unfold v at he
  omega

def SixCore (s : Family) (b : Int) : Prop :=
  s.mem 2 ∧ s.mem 3 ∧ Parity s b ∧ AtFive s b ∧
    Losses s b (s.a 3 + 1) (s.a 3 + 2)

/-- Open geometric and numerical steps of the P(6) route.
The final two branches distinguish the row lengths 2,2 and 1,3.
The first branch still needs both column shapes. -/
structure P6Inputs : Prop where
  centre : ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b → AtFive s b
  deletions : ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b →
    AtFive s b → AllLosses s b
  split : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → ¬ Covers s
  together : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 = s.a 30 % 3 → ¬ Covers s

theorem p6_of_inputs (H : P6Inputs) : P6 := by
  intro s cov
  apply Classical.byContradiction
  intro hn
  have cl : Clean s := by
    rintro x (h|h)
    · exact hn ⟨x,.inl h⟩
    · exact hn ⟨x,.inr (.inl h)⟩
  have ns : NoSix s := fun x h => hn ⟨x,.inr (.inr h)⟩
  have hc := H.centre s cov cl ns
  have h2 := (force_two (s := s) 10 (fun b hb =>
    ⟨(hc b hb).2.1,(hc b hb).2.2.1⟩)).1
  let b := s.a 2 + 1
  have hb : Parity s b := fun _ => by unfold b; omega
  have ha := hc b hb
  have hl := H.deletions s cov cl ns b hb ha
  have hcore : SixCore s b := ⟨h2,force_three hl,hb,ha,
    hl _ _ (fun _ => by omega) (fun _ => by omega) (by omega)⟩
  by_cases he : s.a 15 % 3 = s.a 30 % 3
  · exact H.together s cl ns b hcore he cov
  · exact H.split s cl ns b hcore he cov

end NDCSGeneral.Q3
