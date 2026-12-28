import NDCSGeneral.Q3.DeepCost
import NDCSGeneral.Q3.PairLarge

namespace NDCSGeneral.Q3.Nine
open DP Sieve Three Twenty Tail Forward
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def samples320 (c : Nat) := (List.range 320).map (fun k => c-k)

theorem long_price (n c z : Nat) (l : c ≤ 320)
    (m : 1000*(weight*Grid.value Deep.result.bins (samples320 c)+rate 0*c^3*Deep.result.st.cube) ≤ z*(weight*weight)) :
    Small policy (Deep.route ++ strip 262144 n) c z := by
  have len : (samples320 c).length = 320 := by simp [samples320]
  have rd (k : Nat) : read (samples320 c) k = c-k := by
    by_cases a : k < 320
    · simp [DP.read,samples320,a]
    rw [Deep.above len (by omega),Nat.sub_eq_zero_of_le (by omega)]
  have f : Grid.Fits [(c,1)] (samples320 c) := by
    intro k
    simp [Grid.curve,Grid.knot,rd]
  obtain ⟨base,cube⟩ := Deep.main_meter (U := samples320 c)
    ⟨len,fun k => by rw [rd,rd]; omega⟩ f
  have e : scaled policy (fun _ => c) = fun p j _ => After.price [(c,1)] p j := by
    funext p j u
    simp [scaled,After.price,After.scaleAt,Grid.curve,Grid.hinge,Nat.mul_assoc,show policy = After.policy from rfl]
  rw [←e] at base
  have g := multiply (by decide : 0 < weight) base cube m
  have h := thin_append (w := fun _ => c) (valid_policy 23 262121) (limit_policy n)
    (fun _ => Nat.le_refl _) [] 1
  simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
  unfold Small
  apply Nat.le_trans (Nat.mul_le_mul_left _ (thin_initial ..))
  rw [den_append]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < weight)
  rw [Nat.mul_left_comm weight 1000]
  apply Nat.le_trans (Nat.mul_le_mul_left 1000 h)
  rw [←Nat.mul_assoc 1000,←Nat.mul_assoc z,←Nat.mul_assoc weight]
  exact Nat.mul_le_mul_right _ g

theorem shift_price {c z n : Nat} (h : Small policy (Deep.route ++ strip 262144 n) c z) :
    Small front (Deep.route ++ strip 262144 n) c z := by
  have same : ∀ p ∈ Deep.route ++ strip 262144 n, front p = policy p := by
    intro p m
    rcases List.mem_append.mp m with t|t <;> exact if_neg (by have := (strip_mem.mp t).1; omega)
  obtain ⟨e,g⟩ := envelope_order (v := fun _ => c) (fun _ => Nat.le_refl _) same []
  rw [Small,e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ g) h

theorem l1 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 1 1 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l2 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 2 4 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l4 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 4 40 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l8 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 8 445 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l16 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 16 4069 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l32 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 32 19447 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l64 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 64 69138 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l128 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 128 215883 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l9 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 9 594 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l18 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 18 5312 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l36 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 36 24062 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l72 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 72 83555 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l144 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 144 258717 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

theorem l288 (n : Nat) : Small front (Deep.route ++ strip 262144 n) 288 789620 :=
  shift_price (long_price n _ _ (by decide) (by decide +kernel))

end NDCSGeneral.Q3.Nine
