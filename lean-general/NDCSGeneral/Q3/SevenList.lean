import NDCSGeneral.Q3.PilotSeven
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Forward Nine Ten
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {s : Family} {b r : Int} {p q n : Nat}

theorem triple_value (o : Ordinary n) (eq : [5,q,p].Perm (support n))
    (m : q ∈ [11,13,17,19,23]) (big : 29 ≤ p) : n = 5*q*p := by
  have facts (i : Nat) (a : i ∈ [5,q,p]) := supported.mp (eq.mem_iff.mp a)
  obtain ⟨_,h5,d5⟩ := facts 5 (by simp)
  obtain ⟨_,hq,dq⟩ := facts q (by simp)
  obtain ⟨_,hp,dp⟩ := facts p (by simp)
  apply Nat.dvd_antisymm
  · apply support_dvd o.2.1
    intro i t d
    have g := eq.mem_iff.mpr (supported.mpr
      ⟨Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one o.1 : 0 < n) d,t.leaf o d,d⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl|rfl
    · exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
    · exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  obtain ⟨k,rfl⟩ := d5
  simp at m
  have a : q ∣ k := cancel_fac (Atom.coprime ⟨hq.ordinary.1,hq.2⟩
    (fun d => absurd (leaf_eq hq h5 d) (by omega))) dq
  have e : p ∣ k := cancel_fac (Atom.coprime ⟨hp.ordinary.1,hp.2⟩
    (fun d => absurd (leaf_eq hp h5 d) (by omega))) dp
  obtain ⟨l,rfl⟩ := a
  have z : p ∣ l := cancel_fac (Atom.coprime ⟨hp.ordinary.1,hp.2⟩
    (fun d => absurd (leaf_eq hp hq d) (by omega))) e
  rw [Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ z)

def possibleP (p : Nat) := decide (29 ≤ p) &&
  (List.range p).all fun i => decide (i ∣ p → i = 1)

def smallTriples := [11,13,17,19,23].flatMap fun q =>
  (((List.range (upperP q+1)).filter possibleP).map fun p => 5*q*p)

theorem triples_checked : smallTriples.length = 32 ∧ smallTriples.Nodup := by decide +kernel

def FiniteSeven (s : Family) (b : Int) :=
  ∀ r n, Ordinary n → Slot s b r 6 n → ¬7 ∣ n →
    4 ≤ (support n).length ∨ n ∈ smallTriples

theorem finite_seven (loc : LocalData s b) (pair : Pair s b 7) (cov : Covers s) :
    FiniteSeven s b := by
  intro r n o c off
  rcases ((barrier loc pair cov).2 r n o c off).2 with high|⟨q,m,p,big,eq⟩
  · exact Or.inl high
  have a : atomsOnly (support n) := fun _ z => (supported.mp z).2.1
  have l := pilot_seven loc pair cov a (meets_cross loc.clean o c off) eq m big
  have hp := a p (eq.mem_iff.mp (by simp))
  have t : possibleP p := by
    rw [possibleP,Bool.and_eq_true]
    refine ⟨decide_eq_true big,List.all_eq_true.mpr ?_⟩
    exact fun i k => decide_eq_true (fun d => (hp.2 i d).resolve_right (Nat.ne_of_lt (List.mem_range.mp k)))
  right
  exact List.mem_flatMap.mpr ⟨q,m,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),t⟩,(triple_value o eq m big).symm⟩⟩

end NDCSGeneral.Q3.Eleven
