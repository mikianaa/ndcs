import NDCSGeneral.Q3.ParityRecoloring
import NDCSGeneral.Q3.Pass14.Final14

namespace NDCSGeneral.Q3.Parity

theorem parity_recoloring_noncoverage (s : Family) (h : H s) : ¬ Covers s :=
  no_cover_of_H Fourteen.target s h

theorem odd_squarefree_noncoverage (s : Family) (odd : ∀ d, s.mem d → d%2=1) :
    ¬ Covers s :=
  squarefree_odd_no_cover Fourteen.target s odd

#print axioms parity_recoloring_noncoverage
#print axioms odd_squarefree_noncoverage

end NDCSGeneral.Q3.Parity
