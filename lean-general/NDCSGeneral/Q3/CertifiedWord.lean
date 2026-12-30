import NDCSGeneral.Q3.WildPrice
import NDCSGeneral.Q3.Actual10

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Dead (r u v x : Vec) (a b c : Option Vec) :=
  ∀ y z t, holds a y → holds b z → holds c t → ¬Ten.Pending r u v x y z t

def Strict (r u v w : Vec) (B : Choice) (k : Nat) (x : Vec) (a b c : Option Vec) :=
  k + scale*frontPrice r u v w B x a b c < scale*targetAt r u v w B

instance (r u v w : Vec) (B : Choice) (k : Nat) (x : Vec) (a b c : Option Vec) :
    Decidable (Strict r u v w B k x a b c) := by unfold Strict; infer_instance

theorem certified {r u v w x : Vec} {B : Choice} {a b c : Option Vec} {k : Nat}
    (valid : good B) (late : sumPrice r u v w B ≤ k)
    (early : Strict r u v w B k x a b c) : Dead r u v x a b c := by
  rintro y z t hy hz ht ⟨_,_,_,_,_,_,_,p⟩
  exact reject valid (early_bound r u v w B x hy hz ht) late early p

theorem sum16 (r u v w : Vec) (B : Choice) :
    sumPrice r u v w B = subsets [23,19,17,13] (due r u v w B) := rfl

end NDCSGeneral.Q3.Eleven
