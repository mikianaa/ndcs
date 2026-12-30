import NDCSGeneral.Q3.FortyData
import NDCSGeneral.Q3.TwentyJoin

namespace NDCSGeneral.Q3.Forward
open DP Sieve Three Twenty Tail

def Small (τ : Nat → Nat) (X : Trials) (c z : Nat) :=
  1000*envelope τ (fun _ => c) X [] ≤ z*den τ X

theorem multiply {D A G W Z C R z : Nat} (hw : 0 < W) (h : W*A ≤ D*Z)
    (g : W*G ≤ D*C) (m : 1000*(W*Z+R*C) ≤ z*(W*W)) :
    1000*(W*A+R*G) ≤ W*(z*D) := by
  apply Nat.le_of_mul_le_mul_left _ hw
  calc
    _ = 1000*(W*(W*A)+R*(W*G)) := by rw [Nat.mul_left_comm W 1000,Nat.mul_add,Nat.mul_left_comm W R]
    _ ≤ 1000*(W*(D*Z)+R*(D*C)) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ g))
    _ = D*(1000*(W*Z+R*C)) := by rw [Nat.mul_left_comm D 1000,Nat.mul_add D,Nat.mul_left_comm D W,Nat.mul_left_comm D R]
    _ ≤ D*(z*(W*W)) := Nat.mul_le_mul_left _ m
    _ = _ := by ac_rfl

noncomputable def suffix (n : Nat) := strip 11 (262133+n)

def fixed (c p j : Nat) := Twenty.scaleAt p j c

theorem charged {c z Z C : Nat} (n : Nat)
    (base : weight*bill policy (byCount (fixed c)) route [] ≤ den policy route*Z)
    (cube : weight*growth policy route ≤ den policy route*C)
    (m : 1000*(weight*Z+rate 0*c^3*C) ≤ z*(weight*weight)) :
    Small policy (suffix n) c z := by
  have e : scaled policy (fun _ => c) = fun p j _ => fixed c p j := by
    funext p j u
    simp only [scaled,fixed,Twenty.scaleAt,Grid.hinge,Nat.mul_assoc]
  rw [←thin_bill _ _ _ 1,←e] at base
  have g := multiply (by decide : 0 < weight) base cube m
  have h := thin_append (w := fun _ => c) (valid_policy 11 262133) (limit_policy n)
    (fun _ => Nat.le_refl _) [] 1
  simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at h
  unfold Small suffix
  rw [strip_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (thin_initial ..))
  rw [den_append]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < weight)
  rw [Nat.mul_left_comm weight 1000]
  apply Nat.le_trans (Nat.mul_le_mul_left 1000 h)
  rw [←Nat.mul_assoc 1000,←Nat.mul_assoc z,←Nat.mul_assoc weight]
  exact Nat.mul_le_mul_right _ g

def samples (c : Nat) := (List.range 20).map (fun k => c-k)

theorem regular (n c z : Nat) (l : c ≤ 20)
    (m : 1000*(weight*Grid.value meter128.bins (samples c)+rate 0*c^3*meter128.st.cube) ≤ z*(weight*weight)) :
    Small policy (suffix n) c z := by
  have len : (samples c).length = 20 := by simp [samples]
  have rd (k : Nat) : read (samples c) k = c-k := by
    by_cases a : k < 20
    · simp [DP.read,samples,a]
    rw [Twenty.above len (by omega),Nat.sub_eq_zero_of_le (by omega)]
  have f : Grid.Fits [(c,1)] (samples c) := by
    intro k
    simp [Grid.curve,Grid.knot,rd]
  have e : fixed c = tariff (samples c) := by
    rw [←Twenty.correct_price f]
    funext p j
    simp [fixed,Twenty.price,Grid.curve]
  obtain ⟨b,g⟩ := grid_total (U := samples c) ⟨len,fun k => by rw [rd,rd]; omega⟩
  rw [show scan route seed = meter128 from twenty_scan] at b g
  rw [←e] at b
  exact charged n b g m

theorem expensive (n : Nat) (runOK : audit40 route state0 = (cost128,state128)) :
    Small policy (suffix n) 40 70993 := by
  have v : valid policy route := valid_policy _ _
  have h := prefix_bound (g := fixed 40) (c := 40)
    (initial (τ := policy) (W := weight) (k := lastBin)) v
    (fun p _ j _ => by
      unfold fixed Twenty.scaleAt Grid.hinge
      exact Nat.le_trans (Nat.sub_le ..) (Nat.le_of_eq (by ac_rfl)))
  change run policy (fixed 40) lastBin 40 route (start weight lastBin) = _ at runOK
  rw [runOK] at h
  simp only [mass,den,Nat.one_mul,List.append_nil] at h
  have g := h.2.cube
  rw [policy_moment route v,den_reverse] at g
  exact charged n h.1 g (by decide +kernel)

end NDCSGeneral.Q3.Forward
