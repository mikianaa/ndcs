import NDCSGeneral.Q3.SumCases
namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem stage_sum {r u v w x : Vec} {a b c : Option Vec} {B : Choice} {i j k l : Nat}
    (t : quoteEarly r u v (weightAt w (schedule B) [17,19,23]) (schedule B) 13 (some x) [] [] ≤ i)
    (y : subsets [13] (quoteEarly r u v (weightAt w (schedule B) [19,23]) (schedule B) 17 a) ≤ j)
    (z : subsets [17,13] (quoteEarly r u v (weightAt w (schedule B) [23]) (schedule B) 19 b) ≤ k)
    (h : subsets [19,17,13] (quoteEarly r u v (weightAt w (schedule B) []) (schedule B) 23 c) ≤ l) :
    frontPrice r u v w B x a b c ≤ i + (j + (k + l)) :=
  Nat.add_le_add t (Nat.add_le_add y (Nat.add_le_add z h))

theorem strict_of {r u v w x : Vec} {a b c : Option Vec} {B : Choice} {n k : Nat}
    (e : frontPrice r u v w B x a b c ≤ n)
    (h : k + scale*n < scale*targetAt r u v w B) :
    Strict r u v w B k x a b c :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left scale e)) h

end NDCSGeneral.Q3.Eleven
