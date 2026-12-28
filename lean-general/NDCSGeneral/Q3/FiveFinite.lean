import NDCSGeneral.Q3.FiveTail

namespace NDCSGeneral.Q3.Three
open DP Sieve Tail

def four (p : Nat) :=
  if p > 262144 then sched p else
  if p < 19 then 8 else if p < 37 then 16 else if p < 71 then 32 else
  if p < 137 then 64 else if p < 263 then 128 else if p < 509 then 256 else
  if p < 997 then 512 else if p < 1500 then 1024 else 2*p/3

theorem four_valid (n : Nat) : valid four (strip 7 n) := by
  intro p h
  have e := (strip_mem.mp h).1
  unfold four
  split
  · exact strip_valid _ _ _ h
  repeat' first | omega | split

theorem four_limit (n : Nat) : Limit four (strip 262144 n) weight (rate 0) := by
  intro w c cap S
  have same : ∀ p ∈ strip 262144 n, four p = sched p :=
    fun p h => if_pos (strip_mem.mp h).1
  obtain ⟨e,z⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (tail_limit n w c cap S)

/-- One fixed finite estimate. Only allocations at possible subset products
in the indicated finite list enter the computation. -/
def FivePrefix (a b u v : Nat) :=
  ∀ x : Nat → Nat, (∀ d, x d ≤ 3) →
    let X := strip 7 262137
    weight*thin four (jointScore a b u v four x) X 0 1 +
      rate 0*cubes a b u v*growth four X < weight*((u+v)*a*b*den four X)

theorem prefix_test {a b u v : Nat} (h : FivePrefix a b u v) : FiveTest a b u v := by
  intro M x cap
  refine ⟨262137+M,four,by omega,four_valid _,?_⟩
  rw [strip_add]
  have z := joint_append (four_valid 262137) (four_limit M) cap a b u v
  have pos : 0 < den four (strip 262144 M) := by
    apply den_pos
    intro p hp
    rw [four,if_pos (strip_mem.mp hp).1]
    exact strip_valid _ _ _ hp
  have e := Nat.lt_of_le_of_lt z (Nat.mul_lt_mul_of_pos_right (h x cap) pos)
  rw [den_append]
  apply Nat.lt_of_mul_lt_mul_left (a := weight)
  rw [←Nat.mul_assoc ((u+v)*a*b),←Nat.mul_assoc weight _ (den four (strip (7+262137) M))]
  exact e

theorem of_finite_prices (small : FivePrefix 3 6 38 62) (balanced : FivePrefix 4 5 46 54) :
    TripleRepeat := of_five_tests (prefix_test small) (prefix_test balanced)

end NDCSGeneral.Q3.Three
