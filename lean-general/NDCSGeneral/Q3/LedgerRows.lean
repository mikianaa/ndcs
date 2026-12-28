import NDCSGeneral.Q3.Radix

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def rows (D : Deep.Book) (X : Trials) : Deep.Shares :=
  X.flatMap fun p => (List.range 10).flatMap (D p)

theorem collected (Q : QuoteFn) (C : Curve) (D : Deep.Book) (X : Trials) :
    Deep.receipts Q C D 10 X = Deep.rebate Q C (rows D X) := by
  have cat (U V : Deep.Shares) : Deep.rebate Q C (U++V) =
      Deep.rebate Q C U + Deep.rebate Q C V := by simp [Deep.rebate,tally]
  have inst (p : Nat) (L : List Nat) : tally L (fun i => Deep.rebate Q C (D p i)) =
      Deep.rebate Q C (L.flatMap (D p)) := by
    induction L with
    | nil => rfl
    | cons i L ih => rw [tally_cons,List.flatMap_cons,cat,ih]
  induction X with
  | nil => rfl
  | cons p X ih =>
    rw [Deep.receipts,Deep.instalment,inst,ih,rows,rows,List.flatMap_cons,cat]

theorem merged (X Y : Trials) (D E : Deep.Book) (nd : (X++Y).Nodup) :
    rows (Stream.merge X D E) (X++Y) = rows D X ++ rows E Y := by
  have dis : ∀ p ∈ Y, p ∉ X := by
    induction X with
    | nil => simp
    | cons p X ih =>
      rw [List.cons_append,List.nodup_cons,List.mem_append,not_or] at nd
      intro q h g
      rcases List.mem_cons.mp g with rfl|k
      · exact nd.1.2 h
      exact ih nd.2 q h k
  unfold rows
  rw [List.flatMap_append]
  congr 1
  · rw [List.flatMap_def,List.flatMap_def]; apply congrArg List.flatten; apply List.map_congr_left
    intro p h; rw [Stream.merge,if_pos h]
  rw [List.flatMap_def,List.flatMap_def]; apply congrArg List.flatten; apply List.map_congr_left
  intro p h; rw [Stream.merge,if_neg (dis p h)]

def decode (G : Nat → Curve) (L : Curve) : Deep.Shares := L.map fun z => (G z.1,z.2)

theorem same_rebate (Q : QuoteFn) (C : Curve) (G : Nat → Curve) (L : Curve) :
    Deep.rebate Q C (decode G L) =
    curve L (fun i => curve C (Deep.mixture (G i)) - Q (Deep.mixture (G i))) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases x
    unfold Deep.rebate decode at *
    rw [List.map_cons,tally_cons,curve,ih]

theorem combine_rows (G : Nat → Curve) {U V : Curve} (ok : sameCurve U V)
    (Q : QuoteFn) (C : Curve) :
    Deep.rebate Q C (decode G U) = Deep.rebate Q C (decode G V) := by
  rw [same_rebate,same_rebate,unpack ok]

end NDCSGeneral.Q3.Eleven
