import NDCSGeneral.Q3.GridReserve

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem glue (r w : Vec) (U : List Nat) {a b c : Nat}
    (u : gather true r w U (segment 7 90) (segment 7 0).reverse = a)
    (v : gather true r w U (segment 97 82) (segment 7 90).reverse = b)
    (z : gather true r w U (segment 179 72) (segment 7 172).reverse = c) :
    gather true r w U (segment 7 244) [] = a+b+c := by
  have join (X Y H : Trials) : gather true r w U (X++Y) H =
      gather true r w U X H + gather true r w U Y (X.reverse++H) := by
    induction X generalizing H with
    | nil => simp [gather]
    | cons p X ih =>
      rw [List.cons_append,gather,gather,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
        Nat.add_assoc]
  have e (a b : Nat) (l : 7+a+b≤262144) :
      segment 7 (a+b) = segment 7 a ++ segment (7+a) b := by
    rw [←strip_segment (by omega),strip_add,strip_segment (by omega),strip_segment l]
  rw [e 172 72 (by decide),join,List.append_nil,e 90 82 (by decide),join,List.append_nil]
  rw [←e 90 82 (by decide),z,v]
  exact congrArg (fun x => x+b+c) u

end NDCSGeneral.Q3.Grid
