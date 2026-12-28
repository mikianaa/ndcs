import NDCSGeneral.Q3.BlockDP

namespace NDCSGeneral.Q3.Blocked
open DP Sieve Three Grid After
set_option maxRecDepth 8000

theorem bump_cat (V W : List Nat) (k a : Nat) :
    bump (V++W) k a = if k < V.length then bump V k a ++ W else V ++ bump W (k-V.length) a := by
  induction V generalizing k with
  | nil => simp
  | cons x V ih =>
    cases k with
    | zero => simp [bump]
    | succ k =>
      simp only [List.cons_append,List.length_cons,bump,Nat.succ_lt_succ_iff,Nat.succ_sub_succ,ih]
      split <;> rfl

theorem addAt_flat (B : Banks) (k a : Nat) :
    (addAt B k a).flatten = bump B.flatten k a := by
  induction B generalizing k with
  | nil => rfl
  | cons V B ih =>
    rw [addAt,List.flatten_cons,bump_cat]
    split <;> simp [ih]

theorem fill_flat (t d : Nat) (L : List Nat) (j : Nat) (B : Banks) :
    (fill t d L j B).flatten = Deep.fill t d L j B.flatten := by
  induction L generalizing j B with
  | nil => rfl
  | cons y L ih =>
    simp only [fill,Deep.fill,ih]
    split <;> simp [addAt_flat]

theorem tick_flat (p : Nat) (b : Bank) : flat (tick p b) = Deep.tick p (flat b) := by
  simp only [tick,flat,Deep.tick,fill_flat,addAt_flat]

theorem scan_flat (X : Trials) (b : Bank) : flat (scan X b) = Deep.scan X (flat b) := by
  induction X generalizing b with
  | nil => rfl
  | cons p X ih => rw [scan,ih,tick_flat,Deep.scan]

theorem seed_flat : flat seed = Deep.seed := by decide +kernel

end NDCSGeneral.Q3.Blocked
