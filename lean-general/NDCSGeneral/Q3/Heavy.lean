import NDCSGeneral.Q3.Pass09

namespace NDCSGeneral.Q3.Ten
open Sieve DP Three Twenty Tail Forward Nine
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def firstMoment (X : Trials) := mass policy X (fun S => 2^S.length)

theorem first_cons (X : Trials) (p : Nat) (v : valid policy (p::X)) :
    firstMoment (p::X) = (2*p-policy p+2)*firstMoment X := by
  have := v p (by simp)
  unfold firstMoment
  rw [mass,←scale]
  congr 1
  funext S
  rw [List.length_cons,Nat.pow_succ,show 2*p-policy p+2=2*p-policy p-2+4 by omega]
  grind

theorem gross (c : Nat) (X : Trials) (v : valid policy X) (j d : Nat) :
    thin policy (scaled policy (fun _ => c)) X j d + den policy X * (2^j*c) ≤
      firstMoment X * (2^j*c) := by
  induction X generalizing j d with
  | nil => simp [thin,den,firstMoment,mass]
  | cons p X ih =>
    have h := v p (by simp)
    have u := ih (valid_cons v) (j+1) (d*p)
    have a := ih (valid_cons v) (j+1) d
    have b := Nat.mul_le_mul_left (2*p-policy p-2) (ih (valid_cons v) j d)
    have y := Nat.mul_le_mul_right (den policy X) (Nat.sub_le (2*(2^j*c)) (policy p))
    rw [thin,first_cons _ _ v,den]
    simp only [scaled,Nat.pow_succ] at *
    have eq : 2*p-policy p = (2*p-policy p-2)+2 := by omega
    rw [eq]
    grind

def coarse := fee lastBin 1 1 (fun j => 2^j) Deep.result.st

theorem moments :
    weight * firstMoment Deep.route ≤ den policy Deep.route * coarse ∧
    weight * growth policy Deep.route ≤ den policy Deep.route * Deep.result.st.cube := by
  have v : valid policy Deep.route := valid_policy _ _
  have k : Deep.Shape (Nine.samples320 1) := by
    refine ⟨by simp [Nine.samples320],?_⟩
    intro j
    by_cases l : j < 320
    · simp [DP.read,Nine.samples320,l]
    rw [Deep.above (by simp [Nine.samples320]) (by omega)]
    exact Nat.zero_le _
  have z := Deep.scan_bound k.1 v Deep.seed rfl rfl
  have e := (prefix_bound (g := After.tariff (Nine.samples320 1)) (c := read (Nine.samples320 1) 0)
    (initial (τ := policy) (W := weight) (k := lastBin)) v (fun p _ j _ => Deep.tariff_bound k p j)).2
  unfold Deep.seed at z
  rw [show policy = After.policy from rfl] at e
  rw [List.append_nil,z.2] at e
  change Bounds policy Deep.route.reverse weight lastBin (Deep.scan Deep.route Deep.seed).st at e
  rw [Deep.scanned] at e
  have h := fee_bound (d := 1) (c := 1) e (fun j => 2^j) (fun j _ => show 2^j ≤ 2*1*2^j by omega) (by decide)
  have f : firstMoment Deep.route.reverse = firstMoment Deep.route :=
    mass_perm (List.reverse_perm _) (fun _ _ eq => by rw [eq.length_eq])
  change weight * firstMoment Deep.route.reverse ≤ _ at h
  rw [den_reverse,Nat.mul_one,f] at h
  have u := e.cube
  rw [policy_moment Deep.route v,den_reverse] at u
  exact ⟨h,u⟩

theorem largeTariff (n c z : Nat)
    (m : 1000*(weight*(coarse*c)+rate 0*c^3*Deep.result.st.cube) ≤ z*(weight*weight)) :
    Small front (Deep.route ++ strip 262144 n) c z := by
  have v : valid policy Deep.route := valid_policy _ _
  have h := gross c _ v 0 1
  rw [Nat.pow_zero,Nat.one_mul] at h
  have base := Nat.le_trans (Nat.mul_le_mul_left weight (Nat.le_trans (Nat.le_add_right ..) h))
    (show weight*(firstMoment Deep.route*c) ≤ den policy Deep.route*(coarse*c) by
      rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ moments.1)
  have g := multiply (by decide : 0 < weight) base moments.2 m
  have j := thin_append (w := fun _ => c) v (limit_policy n)
    (fun _ => Nat.le_refl _) [] 1
  simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at j
  apply shift_price
  unfold Small
  apply Nat.le_trans (Nat.mul_le_mul_left _ (thin_initial ..))
  rw [den_append]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < weight)
  rw [Nat.mul_left_comm weight 1000]
  apply Nat.le_trans (Nat.mul_le_mul_left 1000 j)
  rw [←Nat.mul_assoc 1000,←Nat.mul_assoc z,←Nat.mul_assoc weight]
  exact Nat.mul_le_mul_right _ g

end NDCSGeneral.Q3.Ten
