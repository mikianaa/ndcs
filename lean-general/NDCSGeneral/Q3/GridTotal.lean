import NDCSGeneral.Q3.GridLaw

namespace NDCSGeneral.Q3.Grid
open DP Sieve Three Tail

theorem valid_plan (b n : Nat) : valid plan (strip b n) := by
  intro p h
  have := (strip_mem.mp h).2.2.1
  rw [plan]
  by_cases big : 262144 < p
  · rw [if_pos big]; exact strip_valid b n _ h
  rw [if_neg big]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 2) (by omega)

theorem limit_plan (n : Nat) : Limit plan (strip 262144 n) weight (rate 0) := by
  intro w c cap S
  have same : ∀ p ∈ strip 262144 n, plan p = sched p :=
    fun p h => if_pos (strip_mem.mp h).1
  obtain ⟨e,z⟩ := envelope_order (v := w) (fun _ => Nat.le_refl _) same S
  rw [e]
  exact Nat.le_trans (Nat.mul_le_mul_left _ z) (tail_limit n w c cap S)

theorem scan_bound {U X : List Nat} (hu : U.length = 10) (v : valid plan X)
    (m : Meter) (hv : m.bins.length = 10) (hl : m.st.law.length = lastBin+1) :
    let r := run plan (tariff U) lastBin (read U 0) X m.st
    value m.bins U + r.1 ≤ value (scan X m).bins U ∧ r.2 = (scan X m).st := by
  induction X generalizing m with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons p X ih =>
    have := v p (by simp)
    obtain ⟨l,k,c⟩ := tick_bound hu p m (by omega) hv hl
    obtain ⟨a,b⟩ := ih (valid_cons v) (tick p m) l k
    simp only [run,scan,←Nat.add_assoc]
    exact ⟨Nat.le_trans (Nat.add_le_add_right c _) a,b⟩

def Shape (U : List Nat) := U.length = 10 ∧ ∀ k, read U k ≤ read U 0

theorem tariff_bound {U : List Nat} (h : Shape U) (p j : Nat) :
    tariff U p j ≤ 2*read U 0*2^j := by
  let e := 2*2^j
  let b := plan p%e
  let k := plan p/e
  have l : b < e := Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (e-b) (h.2 k))
    (Nat.mul_le_mul_left b (h.2 (k+1))))
  rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt l)]
  exact Nat.le_of_eq (Nat.mul_right_comm ..)

theorem plan_moment (L : List Nat) (v : valid plan L) : moment plan L.reverse = growth plan L := by
  have perm : moment plan L.reverse = moment plan L := by
    apply mass_perm (List.reverse_perm _)
    intro A B e
    rw [e.length_eq]
  rw [perm]
  clear perm
  induction L with
  | nil => rfl
  | cons p L ih =>
    have := v p (by simp)
    rw [moment_law (by omega : 2 ≤ 2*p-plan p),growth,ih (valid_cons v)]

noncomputable def route := strip 7 262137

theorem grid_total {U : List Nat} (h : Shape U) :
    weight*bill plan (byCount (tariff U)) route [] ≤ den plan route * value (scan route seed).bins U ∧
    weight*growth plan route ≤ den plan route*(scan route seed).st.cube := by
  have v : valid plan route := valid_plan _ _
  have z := scan_bound h.1 v seed rfl rfl
  have e := prefix_bound (g := tariff U) (c := read U 0)
    (initial (τ := plan) (W := weight) (k := lastBin)) v (fun p _ j _ => tariff_bound h p j)
  simp only [mass,den,Nat.one_mul,List.append_nil] at e
  have m := e.2.cube
  rw [plan_moment route v,den_reverse] at m
  unfold seed at z
  rw [z.2] at m
  exact ⟨Nat.le_trans e.1 (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left ..) z.1)),m⟩

end NDCSGeneral.Q3.Grid
