import NDCSGeneral.Q3.ExactCharge

namespace NDCSGeneral.Q3.Eleven
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open Deep (PosLin point)

def digitBase := 10^80
def shifted (i k : Nat) := if i ≤ k then digitBase^(k-i) else 0

theorem radix_step (i : Nat) :
    shifted i = fun k => point i k + digitBase * shifted (i+1) k := by
  funext k
  rcases Nat.lt_trichotomy k i with l|rfl|g
  · simp [point,shifted,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega,Nat.ne_of_lt l]
  · simp [point,shifted,show ¬k+1 ≤ k by omega]
  simp only [point,shifted,if_neg (Nat.ne_of_gt g),if_pos (Nat.le_of_lt g),if_pos (show i+1 ≤ k from g),Nat.zero_add]
  rw [show k-i=k-(i+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem digits {F G : ShapeFn → Nat} (a : PosLin F) (b : PosLin G)
    (l : F (fun _ => 1) < digitBase) (r : G (fun _ => 1) < digitBase)
    (same : F (shifted 0) = G (shifted 0)) (i : Nat) : F (point i) = G (point i) := by
  have small (j : Nat) : F (point j) < digitBase ∧ G (point j) < digitBase := by
    have le : ∀ k, point j k ≤ 1 := by intro k; unfold point; split <;> omega
    exact ⟨Nat.lt_of_le_of_lt (a.2 _ _ le) l,Nat.lt_of_le_of_lt (b.2 _ _ le) r⟩
  have step (j : Nat) (eq : F (shifted j) = G (shifted j)) :
      F (point j) = G (point j) ∧ F (shifted (j+1)) = G (shifted (j+1)) := by
    rw [radix_step,a.1,b.1] at eq
    obtain ⟨u,v⟩ := small j
    have m := congrArg (· % digitBase) eq
    have t := congrArg (· / digitBase) eq
    have p : 0 < digitBase := by decide
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v] at m
    simp only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt u,Nat.div_eq_of_lt v,Nat.zero_add] at t
    exact ⟨m,t⟩
  have eq : F (shifted i) = G (shifted i) := by
    induction i with
    | zero => exact same
    | succ i ih => exact (step i ih).2
  exact (step i eq).1

theorem linear_curve (C : Curve) : PosLin (curve C) := by
  constructor
  · intro f g a
    simpa only [Nat.one_mul] using curve_linear C f g 1 a
  intro f g le
  induction C with
  | nil => exact Nat.le_refl _
  | cons x L ih => cases x; exact Nat.add_le_add (Nat.mul_le_mul_left _ (le _)) ih

def sameCurve (U V : Curve) :=
  curve U (fun _ => 1) < digitBase ∧ curve V (fun _ => 1) < digitBase ∧
  curve U (shifted 0) = curve V (shifted 0)

instance (U V : Curve) : Decidable (sameCurve U V) := by unfold sameCurve; infer_instance

theorem restrict_curve (U : Curve) (L : List Nat) (f : ShapeFn)
    (h : ∀ x ∈ U, x.1 ∈ L) :
    curve U (fun i => if i ∈ L then f i else 0) = curve U f := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    cases x
    simp only [curve,ih (fun y m => h _ (List.mem_cons_of_mem _ m))]
    rw [if_pos (h _ (List.mem_cons_self ..))]

theorem unpack {U V : Curve} (ok : sameCurve U V) (f : ShapeFn) :
    curve U f = curve V f := by
  have a := linear_curve U
  have b := linear_curve V
  have d := digits a b ok.1 ok.2.1 ok.2.2
  let L := U.map Prod.fst ++ V.map Prod.fst
  let g := fun i => if i ∈ L then f i else 0
  have z : ∀ i, i ∉ L → g i = 0 := fun _ h => if_neg h
  have eq := Nat.le_antisymm (Deep.lift_points a b L (fun k _ => Nat.le_of_eq (d k)) g z)
    (Deep.lift_points b a L (fun k _ => Nat.le_of_eq (d k).symm) g z)
  rw [←restrict_curve U L f (fun _ h => List.mem_append_left _ (List.mem_map_of_mem h)),
      ←restrict_curve V L f (fun _ h => List.mem_append_right _ (List.mem_map_of_mem h))]
  exact eq

end NDCSGeneral.Q3.Eleven
