import NDCSGeneral.Q3.P6

namespace NDCSGeneral.Q3

structure LocalData (s : Family) (b : Int) : Prop where
  clean : Clean s
  parity : Parity s b
  six : ∃ r, Row s r ∧ Six s b r
  no6 : s.mem 6 → s.a 6 % 2 ≠ b % 2
  no2p : ∀ p, Leaf p → s.mem (2*p) → s.a (2*p) % 2 ≠ b % 2

theorem local_data (H : P6) (T : TripleRepeat) {s : Family} (cov : Covers s)
    (cl : Clean s) {b : Int} (hb : Parity s b) : LocalData s b :=
  ⟨cl,hb,some_six H cov cl hb,no_active_six T cov cl hb,
    fun _ => no_active_two_p H cov cl hb⟩

structure LastRow (s : Family) (b r : Int) : Prop where
  loc : LocalData s b
  pair : Pair s b 5
  two : s.mem 2
  good : Good s b r
  diff : s.a 15 % 3 ≠ r % 3
  six : Six s b r
  noB : ∀ p, Leaf p → ¬Slot s b r 3 p
  through : ∀ t, Ordinary t → Slot s b r 2 t → 5 ∣ t

def HasC (s : Family) (b r : Int) : Prop := ∃ p, Leaf p ∧ Slot s b r 6 p

/-- Remaining Q-specific obligations. The first includes the packing
alternative and its star exclusion. These are propositions to prove. -/
structure Inputs : Prop where
  packing : ∀ s b, LocalData s b → Covers s → ∃ p, Pair s b p
  large : ∀ s b p, LocalData s b → Pair s b p → 11 ≤ p → ¬Covers s
  seven : ∀ s b, LocalData s b → Pair s b 7 → ¬Covers s
  different : ∀ s b r, LastRow s b r → s.a 30 % 3 = r % 3 → ¬Covers s
  empty : ∀ s b r, LastRow s b r → s.a 15 % 3 = s.a 30 % 3 → ¬HasC s b r → ¬Covers s
  singleton : ∀ s b r, LastRow s b r → s.a 15 % 3 = s.a 30 % 3 → HasC s b r → ¬Covers s

theorem pair_five (I : Inputs) {s : Family} {b : Int} (hl : LocalData s b)
    (cov : Covers s) : Pair s b 5 := by
  obtain ⟨p,hp⟩ := I.packing s b hl cov
  have h5 := hp.1.1
  have hn : ¬11 ≤ p := fun h => I.large s b p hl hp h cov
  have h2 := hp.1.ordinary.2.2.1
  have h3 := hp.1.ordinary.2.2.2
  have h : p = 5 ∨ p = 7 := by omega
  rcases h with rfl|rfl
  · exact hp
  exact False.elim (I.seven s b hl hp cov)

theorem last_row (H : P6) {s : Family} (cov : Covers s) {b r : Int}
    (hl : LocalData s b) (h2 : s.mem 2) (hp : Pair s b 5)
    (hr : Row s r) (hne : s.a 15 % 3 ≠ r % 3) : LastRow s b r := by
  have h6 := other_rows H cov hl.clean hl.parity hp.1 hp.2.1 hr hne
  refine ⟨hl,hp,h2,⟨hl.parity,hr,?_⟩,hne,h6,?_,fun _ => hp.through hl.clean⟩
  · intro h
    exact hl.no6 h.1 (h.2.1 (by decide))
  · intro p h hslot
    exact h6.excludes hl.clean h (.inr rfl) hslot.1 (hslot.2.2 (by decide))

theorem q3_of_inputs (H : P6) (T : TripleRepeat) (I : Inputs) : Target := by
  intro s cov
  apply Classical.byContradiction
  intro hn
  have cl : Clean s := fun x h => hn ⟨x,h⟩
  have loc := fun b (hb : Parity s b) => local_data H T cov cl hb
  have hp := fun b hb => pair_five I (loc b hb) cov
  have h2 := (force_two (s := s) 30 (fun b hb =>
    ⟨(hp b hb).2.2.1,(hp b hb).2.2.2.1⟩)).1
  let b := s.a 2 + 1
  have hb : Parity s b := fun _ => by unfold b; omega
  have last := fun {r} (hr : Row s r) => last_row H cov (loc b hb) h2 (hp b hb) hr
  by_cases he : s.a 15 % 3 = s.a 30 % 3
  · obtain ⟨r,hr,hne⟩ := another_row s (s.a 15)
    have L := last hr hne
    by_cases hc : HasC s b r
    · exact I.singleton s b r L he hc cov
    · exact I.empty s b r L he hc cov
  have hr := ternary_row cl (d := 30) (hp b hb).2.2.1 (by decide) (by decide)
  exact I.different s b _ (last hr he) rfl cov

end NDCSGeneral.Q3
