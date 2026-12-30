import NDCSGeneral.Q3.Saturated
import NDCSGeneral.Q3.CentreFinish

namespace NDCSGeneral.Q3.Nine
open Forward
set_option maxHeartbeats 2000000

def SingleData (s : Family) (b r : Int) :=
  s.mem 5 ∧ Tagged s b (s.a 15) 3 5 ∧ mass4 s b (s.a 15) 5 = 3 ∧
  ∀ q, Leaf q → Slot s b r 6 q → 7 ≤ q ∧
    (∀ n, Ordinary n → Slot s b r 2 n → 5 ∣ n ∧ q ∣ n) ∧
    ∀ n, Ordinary n → Slot s b r 3 n → q ∣ n

theorem single_data {s : Family} {b r : Int} (l : LastRow s b r)
    (eq : s.a 15%3 = s.a 30%3) (hc : HasC s b r) (cov : Covers s) : SingleData s b r := by
  have out (q : Nat) (hp : Leaf q) (c : Slot s b r 6 q) : q ≠ 5 := by
    rintro rfl
    exact l.diff (eq.trans (c.2.2 (by decide)))
  obtain ⟨q,hq,c⟩ := hc
  have min : 3 ≤ mass4 s b (s.a 15) 5 := Nat.le_of_not_gt
    (fun low => no_mark cov l.loc l.pair (by omega) hq (out q hq c) c)
  have na : ¬Tagged s b (s.a 15) 1 5 :=
    fun x => l.loc.no2p 5 l.pair.1 x.2.2.1.1 (x.2.2.1.2.1 (by decide))
  have t : Tagged s b (s.a 15) 3 5 :=
    Classical.byContradiction fun x => Nat.not_le_of_gt min (pivot_ac x na)
  have u := tagC_sub t
  have a : Tagged s b (s.a 15) 0 5 ∧ mass4 s b (s.a 15) 5 = 3 := by
    by_cases x : Tagged s b (s.a 15) 0 5 <;> simp [mass4,copies,Sieve.count,x,na,t,u] at min ⊢
  have m : s.mem 5 := (a.1.2.resolve_right fun y => l.loc.no2p 5 l.pair.1 y.1 (y.2.1 (by decide))).1
  refine ⟨m,t,a.2,?_⟩
  intro p hp cp
  have := out p hp cp
  have := tiers hp
  exact ⟨by omega,fun n g v => ⟨l.through n g v,c_singleton l.loc.clean hp cp g (.inl v)⟩,
    fun _ g v => c_singleton l.loc.clean hp cp g (.inr v)⟩

structure RemainingP6 : Prop where
  centre : ∀ s, Clean s → NoSix s → ∀ b, Parity s b → ¬AtFive s b →
    Forward.LiveCentre s b → Focus s b → ¬Covers s
  pure : ∀ s, Clean s → NoSix s → ∀ b, SixCore s b →
    s.a 15 % 3 ≠ s.a 30 % 3 → s.a 15 % 5 = s.a 30 % 5 →
    Grid.LivePure s b → Seven.TightPure s b → Eight.Restricted s b → Dense.Necessary s b → ¬Covers s

structure RemainingQ : Prop where
  packing : ∀ s b, LocalData s b → Covers s → ∃ p, Pair s b p
  seven : ∀ s b, LocalData s b → Pair s b 7 → SevenData s b → ¬Covers s
  empty : ∀ s b r, LastRow s b r → s.a 15 % 3 = s.a 30 % 3 → ¬HasC s b r → ¬Covers s
  singleton : ∀ s b r, LastRow s b r → s.a 15 % 3 = s.a 30 % 3 → HasC s b r →
    SingleData s b r → ¬Covers s

theorem remaining (h : RemainingP6) : Eight.RemainingP6 := by
  constructor
  · intro s cl ns b hb no live cov
    exact h.centre s cl ns b hb no live (focus cov cl ns hb no) cov
  intro s cl ns b core ne eq live t g cov
  exact h.pure s cl ns b core ne eq live t g (Dense.necessary cov cl core ne g) cov

theorem inputs (h : RemainingQ) : Inputs := by
  refine ⟨h.packing,large,?_,different,h.empty,?_⟩
  · intro s b l a cov
    exact h.seven s b l a (restrict_seven cov l a) cov
  intro s b r l e c cov
  exact h.singleton s b r l e c (single_data l e c cov) cov

theorem p6_reduced (h : RemainingP6) : P6 := Eight.p6_reduced (remaining h)

theorem q3_reduced (h : RemainingP6) (i : RemainingQ) : Target :=
  q3_of_inputs (p6_reduced h) Three.triple_repeat (inputs i)

end NDCSGeneral.Q3.Nine
