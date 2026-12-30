import NDCSGeneral.Q3.FurtherProof
import NDCSGeneral.Q3.NextTail

namespace NDCSGeneral.Q3.Next
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def tick (p : Nat) (m : Meter) :=
  let d := 2*p-policy p
  Meter.mk (step lastBin d m.st)
    (Deep.fill (policy p) d m.st.law 0 (bump m.bins 0 (up (2*m.st.bucket) d)))

def scan : List Nat → Meter → Meter
  | [], m => m
  | p::X, m => scan X (tick p m)



def tariff (U : List Nat) (p j : Nat) := interpolate U (policy p) j

theorem tick_bound {U : List Nat} (hu : U.length = 320) (p : Nat) (m : Meter)
    (hd : 0 < 2*p-policy p) (hv : m.bins.length = 320) (hl : m.st.law.length = lastBin+1) :
    (tick p m).bins.length = 320 ∧ (tick p m).st.law.length = lastBin+1 ∧
    value m.bins U + fee lastBin (read U 0) (2*p-policy p) (tariff U p) m.st ≤
      value (tick p m).bins U := by
  let D := 2*p-policy p
  have z := Deep.fill_bound (policy p) hd hu m.st.law 0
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

theorem scan_bound {U X : List Nat} (hu : U.length = 320) (v : valid policy X)
    (m : Meter) (hv : m.bins.length = 320) (hl : m.st.law.length = lastBin+1) :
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

theorem tariff_bound {U : List Nat} (h : Deep.Shape U) (p j : Nat) :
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

noncomputable def route := strip 23 1048553

theorem grid_total {U : List Nat} (h : Deep.Shape U) :
    weight*bill policy (byCount (tariff U)) route [] ≤ den policy route * value (scan route Deep.seed).bins U ∧
    weight*growth policy route ≤ den policy route*(scan route Deep.seed).st.cube := by
  have v : valid policy route := legal _ _
  have z := scan_bound h.1 v Deep.seed rfl rfl
  have e := prefix_bound (g := tariff U) (c := read U 0)
    (initial (τ := policy) (W := weight) (k := lastBin)) v (fun p _ j _ => tariff_bound h p j)
  simp only [mass,den,Nat.one_mul,List.append_nil] at e
  have m := e.2.cube
  rw [policy_moment route v,den_reverse] at m
  unfold Deep.seed at z
  rw [z.2] at m
  exact ⟨Nat.le_trans e.1 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left ..) z.1)),m⟩

theorem correct_price {C : Curve} {U : List Nat} (h : Fits C U) : price C = tariff U := by
  funext p j
  let e := 2*2^j
  have he : 0 < e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have eq : scaleAt p j = fun x => (e-policy p%e)*knot (policy p/e) x +
      policy p%e*knot (policy p/e+1) x := funext (interpolated e (policy p) he)
  rw [price,eq,curve_linear,h,h]; rfl


theorem old_prefix (X : Trials) (m : Meter) (h : ∀ p ∈ X, p ≤ 262144) :
    scan X m = Deep.scan X m := by
  induction X generalizing m with
  | nil => rfl
  | cons p X ih =>
    have eq : tick p m = Deep.tick p m := by
      simp only [tick,Deep.tick,policy,if_pos (h p (by simp))]
    rw [scan,eq,Deep.scan,ih _ (fun _ t => h _ (List.mem_cons_of_mem _ t))]

theorem following (X : Trials) (b : Blocked.Bank) (h : ∀ p ∈ X, 262144 < p ∧ p ≤ 1048576) :
    scan X (Blocked.flat b) = Blocked.flat (Further.walk X b) := by
  induction X generalizing b with
  | nil => rfl
  | cons p X ih =>
    obtain ⟨l,u⟩ := h p (by simp)
    have eq : tick p (Blocked.flat b) = Blocked.flat (Further.tick p b) := by
      simp only [tick,Further.tick,Blocked.flat,policy,if_neg (Nat.not_le.mpr l),if_pos u,
        Blocked.fill_flat,Blocked.addAt_flat]
    rw [scan,eq,Further.walk,ih _ (fun _ t => h _ (List.mem_cons_of_mem _ t))]

theorem link (X Y : Trials) (m : Meter) : scan (X++Y) m = scan Y (scan X m) := by
  induction X generalizing m with
  | nil => rfl
  | cons p X ih => exact ih (tick p m)

theorem split_route : route = Deep.route ++ strip 262144 786432 := strip_add 23 262121 786432

end NDCSGeneral.Q3.Next
