import NDCSGeneral.Q3.FiveGap

namespace NDCSGeneral.Q3.Three
open DP Sieve

def fiveCube := 8580924165340708662279781856247025165590827
def price36 := 1879848830518063963666371771376137857474
def price45 := 1874911606819585257763597286123033175607
def saving36 := 94*weight

def FiveRun (a b u v z : Nat) :=
  ∃ s, run four (ceiling5 a b u v four) lastBin (8*((u+v)*a*b))
    (strip 7 262137) (start weight lastBin) = (z,s) ∧ s.cube = fiveCube

def Discount36 :=
  ∀ x, (∀ d, x d ≤ 3) →
    den four (strip 7 262137)*saving36 ≤
    weight*thin four (gap5 3 6 38 62 four x) (strip 7 262137) 0 1

theorem margin36 : weight*price36 + rate 0*cubes 3 6 38 62*fiveCube <
    weight*(weight*((38+62)*3*6)+saving36) := by decide +kernel

theorem margin45 : weight*price45 + rate 0*cubes 4 5 46 54*fiveCube <
    weight*(weight*((46+54)*4*5)+0) := by decide +kernel

theorem of_five_calculations (r : FiveRun 3 6 38 62 price36)
    (s : FiveRun 4 5 46 54 price45) (discount : Discount36) : TripleRepeat := by
  obtain ⟨y,ry,cy⟩ := r
  obtain ⟨z,rz,cz⟩ := s
  apply of_finite_prices
  · exact gap_prefix (by decide) (by decide) price36 y ry saving36 discount (by rw [cy]; exact margin36)
  exact gap_prefix (by decide) (by decide) price45 z rz 0
    (by intros; rw [Nat.mul_zero]; exact Nat.zero_le _) (by rw [cz]; exact margin45)

end NDCSGeneral.Q3.Three
