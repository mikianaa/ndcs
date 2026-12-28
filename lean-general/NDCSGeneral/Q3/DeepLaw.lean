import NDCSGeneral.Q3.DeepDP
import NDCSGeneral.Q3.AfterPaid

namespace NDCSGeneral.Q3.Deep
open After
set_option maxRecDepth 12000
open DP Sieve Three Grid Tail

variable {V U : List Nat} {d : Nat}
theorem above (h : U.length = 320) {k : Nat} (l : 320 ≤ k) : read U k = 0 := by
  simp [DP.read,List.getElem?_eq_none (show U.length ≤ k by omega)]

theorem fill_bound (t : Nat) (hd : 0 < d) (hu : U.length = 320) (L : List Nat) (j : Nat)
    (hv : V.length = 320) :
    (fill t d L j V).length = 320 ∧
    d*value V U + dot (fun i => interpolate U t (j+i)) L L.length ≤
    d*value (fill t d L j V) U := by
  induction L generalizing j V with
  | nil => simp [fill,dot,hv]
  | cons y L ih =>
    let e := 2*2^j
    let k := t/e
    let b := t%e
    rw [List.length_cons,cons_dot,fill]
    split
    · next l =>
      have z := ih (j+1) (V := bump (bump V k (up ((e-b)*y) d)) (k+1) (up (b*y) d))
        (by simp [bump_length,hv])
      refine ⟨z.1,Nat.le_trans ?_ z.2⟩
      rw [bump_value (by rw [bump_length,hv,hu]),bump_value (hv.trans hu.symm)]
      change _ + (((e-b)*read U k+b*read U (k+1))*y+_) ≤ _
      rw [Nat.add_mul,Nat.mul_add d,Nat.mul_add d]
      have := rounding hd (e-b) y (read U k)
      have := rounding hd b y (read U (k+1))
      omega
    next l =>
      have a : 320 ≤ k := Nat.le_of_not_gt l
      have z := ih (j+1) hv
      have eq : interpolate U t j = 0 := by
        change (e-b)*read U k+b*read U (k+1) = 0
        simp [above hu a,above hu (show 320 ≤ k+1 by omega)]
      simpa [eq] using z



theorem tick_bound (hu : U.length = 320) (p : Nat) (m : Meter)
    (hd : 0 < 2*p-policy p) (hv : m.bins.length = 320) (hl : m.st.law.length = lastBin+1) :
    (tick p m).bins.length = 320 ∧ (tick p m).st.law.length = lastBin+1 ∧
    value m.bins U + fee lastBin (read U 0) (2*p-policy p) (After.tariff U p) m.st ≤
      value (tick p m).bins U := by
  let D := 2*p-policy p
  have z := fill_bound (policy p) hd hu m.st.law 0
    (V := bump m.bins 0 (up (2*m.st.bucket) D)) (by rw [bump_length,hv])
  refine ⟨z.1,by simp [tick,step,conv_len,hl],?_⟩
  have a := z.2
  rw [bump_value (hv.trans hu.symm),Nat.mul_add,hl] at a
  simp only [Nat.zero_add] at a
  have b := rounding hd 2 m.st.bucket (read U 0)
  change D*value m.bins U + D*(_*_) + dot (After.tariff U p) m.st.law (lastBin+1) ≤
    D*value (tick p m).bins U at a
  change _ + up _ D ≤ _
  have c : dot (After.tariff U p) m.st.law (lastBin+1) + 2*read U 0*m.st.bucket ≤
      D*(value (tick p m).bins U - value m.bins U) := by
    rw [Nat.mul_sub]; unfold D at *; omega
  rw [Nat.add_comm]
  apply Nat.add_le_of_le_sub
  · unfold D at *; exact Nat.le_of_mul_le_mul_left (by omega) hd
  unfold up
  apply (Nat.div_le_iff_le_mul_add_pred hd).mpr
  unfold D at *; omega

theorem scan_bound {U X : List Nat} (hu : U.length = 320) (v : valid policy X)
    (m : Meter) (hv : m.bins.length = 320) (hl : m.st.law.length = lastBin+1) :
    let r := run policy (After.tariff U) lastBin (read U 0) X m.st
    value m.bins U + r.1 ≤ value (scan X m).bins U ∧ r.2 = (scan X m).st := by
  induction X generalizing m with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons p X ih =>
    have := v p (by simp)
    obtain ⟨l,k,c⟩ := tick_bound hu p m (by omega) hv hl
    obtain ⟨a,b⟩ := ih (valid_cons v) (tick p m) l k
    simp only [run,scan,←Nat.add_assoc]
    exact ⟨Nat.le_trans (Nat.add_le_add_right c _) a,b⟩

def Shape (U : List Nat) := U.length = 320 ∧ ∀ k, read U k ≤ read U 0

theorem tariff_bound {U : List Nat} (h : Shape U) (p j : Nat) :
    After.tariff U p j ≤ 2*read U 0*2^j := by
  let e := 2*2^j
  let b := policy p%e
  let k := policy p/e
  have l : b < e := Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (e-b) (h.2 k))
    (Nat.mul_le_mul_left b (h.2 (k+1))))
  rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt l)]
  exact Nat.le_of_eq (Nat.mul_right_comm ..)

noncomputable def route := strip 23 262121

theorem grid_total {U : List Nat} (h : Shape U) :
    weight*bill policy (byCount (After.tariff U)) route [] ≤ den policy route * value (scan route seed).bins U ∧
    weight*growth policy route ≤ den policy route*(scan route seed).st.cube := by
  have v : valid policy route := valid_policy _ _
  have z := scan_bound h.1 v seed rfl rfl
  have e := prefix_bound (g := After.tariff U) (c := read U 0)
    (initial (τ := policy) (W := weight) (k := lastBin)) v (fun p _ j _ => tariff_bound h p j)
  simp only [mass,den,Nat.one_mul,List.append_nil] at e
  have m := e.2.cube
  rw [policy_moment route v,den_reverse] at m
  unfold seed at z
  rw [z.2] at m
  exact ⟨Nat.le_trans e.1 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left ..) z.1)),m⟩

end NDCSGeneral.Q3.Deep
