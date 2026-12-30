import NDCSGeneral.Q3.TwentyDP

namespace NDCSGeneral.Q3.Twenty
open DP Sieve Three Grid Tail

variable {V U : List Nat} {d : Nat}
theorem above (h : U.length = 20) {k : Nat} (l : 20 ≤ k) : read U k = 0 := by
  simp [DP.read,List.getElem?_eq_none (show U.length ≤ k by omega)]

theorem fill_bound (t : Nat) (hd : 0 < d) (hu : U.length = 20) (L : List Nat) (j : Nat)
    (hv : V.length = 20) :
    (fill t d L j V).length = 20 ∧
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
      have a : 20 ≤ k := Nat.le_of_not_gt l
      have z := ih (j+1) hv
      have eq : interpolate U t j = 0 := by
        change (e-b)*read U k+b*read U (k+1) = 0
        simp [above hu a,above hu (show 20 ≤ k+1 by omega)]
      simpa [eq] using z

def tariff (U : List Nat) (p j : Nat) := interpolate U (policy p) j

theorem tick_bound (hu : U.length = 20) (p : Nat) (m : Meter)
    (hd : 0 < 2*p-policy p) (hv : m.bins.length = 20) (hl : m.st.law.length = lastBin+1) :
    (tick p m).bins.length = 20 ∧ (tick p m).st.law.length = lastBin+1 ∧
    value m.bins U + fee lastBin (read U 0) (2*p-policy p) (tariff U p) m.st ≤
      value (tick p m).bins U := by
  let D := 2*p-policy p
  have z := fill_bound (policy p) hd hu m.st.law 0
    (V := bump m.bins 0 (up (2*m.st.bucket) D)) (by rw [bump_length,hv])
  refine ⟨z.1,by simp [tick,step,conv_len,hl],?_⟩
  have a := z.2
  rw [bump_value (hv.trans hu.symm),Nat.mul_add,hl] at a
  simp only [Nat.zero_add] at a
  have b := rounding hd 2 m.st.bucket (read U 0)
  change D*value m.bins U + D*(_*_) + dot (tariff U p) m.st.law (lastBin+1) ≤
    D*value (tick p m).bins U at a
  change _ + up _ D ≤ _
  have c : dot (tariff U p) m.st.law (lastBin+1) + 2*read U 0*m.st.bucket ≤
      D*(value (tick p m).bins U - value m.bins U) := by
    rw [Nat.mul_sub]; unfold D at *; omega
  rw [Nat.add_comm]
  apply Nat.add_le_of_le_sub
  · unfold D at *; exact Nat.le_of_mul_le_mul_left (by omega) hd
  unfold up
  apply (Nat.div_le_iff_le_mul_add_pred hd).mpr
  unfold D at *; omega

theorem valid_policy (b n : Nat) : valid policy (strip b n) := by
  intro p h
  have := (strip_mem.mp h).2.2.1
  rw [policy]
  by_cases big : 262144 < p
  · rw [if_pos big]; exact strip_valid b n _ h
  rw [if_neg big]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 2) (by omega)

theorem limit_policy (n : Nat) : Limit policy (strip 262144 n) weight (rate 0) := by
  intro w c cap S
  have same : ∀ p ∈ strip 262144 n, policy p = sched p :=
    fun p h => if_pos (strip_mem.mp h).1
  obtain ⟨e,z⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (tail_limit n w c cap S)

theorem scan_bound {U X : List Nat} (hu : U.length = 20) (v : valid policy X)
    (m : Meter) (hv : m.bins.length = 20) (hl : m.st.law.length = lastBin+1) :
    let r := run policy (tariff U) lastBin (read U 0) X m.st
    value m.bins U + r.1 ≤ value (scan X m).bins U ∧ r.2 = (scan X m).st := by
  induction X generalizing m with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons p X ih =>
    have := v p (by simp)
    obtain ⟨l,k,c⟩ := tick_bound hu p m (by omega) hv hl
    obtain ⟨a,b⟩ := ih (valid_cons v) (tick p m) l k
    simp only [run,scan,←Nat.add_assoc]
    exact ⟨Nat.le_trans (Nat.add_le_add_right c _) a,b⟩

def Shape (U : List Nat) := U.length = 20 ∧ ∀ k, read U k ≤ read U 0

theorem tariff_bound {U : List Nat} (h : Shape U) (p j : Nat) :
    tariff U p j ≤ 2*read U 0*2^j := by
  let e := 2*2^j
  let b := policy p%e
  let k := policy p/e
  have l : b < e := Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (e-b) (h.2 k))
    (Nat.mul_le_mul_left b (h.2 (k+1))))
  rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt l)]
  exact Nat.le_of_eq (Nat.mul_right_comm ..)

theorem policy_moment (L : List Nat) (v : valid policy L) : moment policy L.reverse = growth policy L := by
  have perm : moment policy L.reverse = moment policy L := by
    apply mass_perm (List.reverse_perm _)
    intro A B e
    rw [e.length_eq]
  rw [perm]
  clear perm
  induction L with
  | nil => rfl
  | cons p L ih =>
    have := v p (by simp)
    rw [moment_law (by omega : 2 ≤ 2*p-policy p),growth,ih (valid_cons v)]

noncomputable def route := strip 11 262133

theorem grid_total {U : List Nat} (h : Shape U) :
    weight*bill policy (byCount (tariff U)) route [] ≤ den policy route * value (scan route seed).bins U ∧
    weight*growth policy route ≤ den policy route*(scan route seed).st.cube := by
  have v : valid policy route := valid_policy _ _
  have z := scan_bound h.1 v seed rfl rfl
  have e := prefix_bound (g := tariff U) (c := read U 0)
    (initial (τ := policy) (W := weight) (k := lastBin)) v (fun p _ j _ => tariff_bound h p j)
  simp only [mass,den,Nat.one_mul,List.append_nil] at e
  have m := e.2.cube
  rw [policy_moment route v,den_reverse] at m
  unfold seed at z
  rw [z.2] at m
  exact ⟨Nat.le_trans e.1 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left ..) z.1)),m⟩

def scaleAt (p j : Nat) := Grid.hinge (2*2^j) (policy p)
def price (C : Curve) (p j : Nat) := curve C (scaleAt p j)
theorem correct_price {C : Curve} {U : List Nat} (h : Fits C U) : price C = tariff U := by
  funext p j
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-policy p%e)*knot (policy p/e) x +
      policy p%e*knot (policy p/e+1) x := funext (interpolated e (policy p) he)
  rw [price,eq,curve_linear,h,h]; rfl

theorem continuation_price (C : Curve) (X Y : Trials) (v : valid policy X)
    (tail : Limit policy Y weight (rate 0)) :
    weight*thin policy (fun p j _ => price C p j) (X++Y) 0 1 ≤
    (weight*thin policy (fun p j _ => price C p j) X 0 1 + rate 0*moment3 C*growth policy X)*den policy Y := by
  induction C with
  | nil =>
    have z (L : Trials) : thin policy (fun p j _ => price [] p j) L 0 1 = 0 := by
      have e := thin_linear (τ := policy) (fun _ _ _ => 0) (fun _ _ _ => 0) 0 0 L 0 1
      simp only [Nat.zero_mul,Nat.add_zero] at e
      exact e
    rw [z,Nat.mul_zero]; exact Nat.zero_le _
  | cons x C ih =>
    obtain ⟨k,a⟩ := x
    have h := thin_append (w := fun _ => k) v tail (fun _ => Nat.le_refl _) [] 1
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
    have eq (L : Trials) : thin policy (fun p j _ => price ((k,a)::C) p j) L 0 1 =
        a*thin policy (scaled policy (fun _ => k)) L 0 1 +
        thin policy (fun p j _ => price C p j) L 0 1 := by
      have e := thin_linear (τ := policy) (scaled policy (fun _ => k)) (fun p j _ => price C p j) a 1 L 0 1
      simp only [Nat.one_mul,price,curve,scaled,scaleAt,Grid.hinge,Nat.mul_assoc] at e ⊢
      exact e
    rw [eq,eq,Nat.mul_add,Nat.mul_left_comm weight a]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left a h) ih)
    rw [show moment3 ((k,a)::C) = a*k^3+moment3 C by rfl]
    exact Nat.le_of_eq (by grind)


end NDCSGeneral.Q3.Twenty
