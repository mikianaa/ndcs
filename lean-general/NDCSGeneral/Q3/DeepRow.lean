import NDCSGeneral.Q3.DeepMix

namespace NDCSGeneral.Q3.Deep
open DP Sieve Three Grid Pure Tail After
set_option maxHeartbeats 2500000

def insertWt (p : Nat) : Trials → Trials
  | [] => [p]
  | q::T => if After.failWt p ≤ After.failWt q then p::q::T else q::insertWt p T

def ordered : Trials → Trials
  | [] => []
  | p::H => insertWt p (ordered H)

theorem insert_perm (p : Nat) (H : Trials) : (insertWt p H).Perm (p::H) := by
  induction H with
  | nil => exact List.Perm.refl _
  | cons q H ih =>
    rw [insertWt]
    split
    · exact List.Perm.refl _
    exact (ih.cons q).trans (List.Perm.swap _ _ _)

theorem ordered_perm (H : Trials) : (ordered H).Perm H := by
  induction H with
  | nil => exact List.Perm.nil
  | cons p H ih => exact (insert_perm p (ordered H)).trans (ih.cons p)

/-- The factor outside the omitted-success polynomial includes the
selection-size mass, the erased constants and the fixed price scale. -/
def supply (p : Nat) (H : Trials) (h m : Nat) (f : ShapeFn) :=
  let I := (ordered H).take h
  let B := (ordered H).drop h
  weight * (coeff After.missWt H h * (factors After.failWt I *
    partialLaw B m (fun j => interp p (h+j) f)))

def due (p : Nat) (H : Trials) (D : Shares) (f : ShapeFn) :=
  After.divisor p H * spend D f

def point (k j : Nat) := if j=k then 1 else 0

def keys (D : Shares) := D.flatMap fun x => x.1.map Prod.fst

def backed (p : Nat) (H : Trials) (h m : Nat) (D : Shares) :=
  (keys D).all fun k => decide (due p H D (point k) ≤ supply p H h m (point k))

def PosLin (F : ShapeFn → Nat) :=
  (∀ f g a, F (fun i => f i + a*g i) = F f + a*F g) ∧
  (∀ f g, (∀ i, f i ≤ g i) → F f ≤ F g)

theorem due_linear (p : Nat) (H : Trials) (D : Shares) : PosLin (due p H D) := by
  have eq (R : Curve) (f g : ShapeFn) (a : Nat) :
      curve R (fun i => f i + a*g i) = curve R f + a*curve R g := by
    simpa only [Nat.one_mul] using curve_linear R f g 1 a
  constructor
  · intro f g a
    simp only [due,spend,eq,Nat.mul_add,Nat.mul_left_comm _ a,tally_add,←tally_mul]
  intro f g le
  apply Nat.mul_le_mul_left
  apply tally_le
  intro x _
  apply Nat.mul_le_mul_left
  generalize x.1 = R
  induction R with
  | nil => exact Nat.le_refl _
  | cons v R ih => cases v; exact Nat.add_le_add (Nat.mul_le_mul_left _ (le _)) ih

theorem supply_linear (p : Nat) (H : Trials) (h m : Nat) : PosLin (supply p H h m) := by
  constructor
  · intro f g a
    have e (j : Nat) : interp p (h+j) (fun i => f i + a*g i) =
        interp p (h+j) f + a * interp p (h+j) g := by
      simp only [interp,Nat.mul_add,Nat.mul_left_comm _ a]; omega
    simp only [supply,e,partialLaw]
    suffices ∀ L k, dot (fun j => coeff After.failWt ((ordered H).drop h) j *
        (interp p (h+j) f + a*interp p (h+j) g)) L k =
        dot (fun j => coeff After.failWt ((ordered H).drop h) j * interp p (h+j) f) L k +
        a*dot (fun j => coeff After.failWt ((ordered H).drop h) j * interp p (h+j) g) L k by
      rw [this]; simp only [Nat.mul_add,Nat.mul_left_comm _ a]
    intro L k
    induction k with
    | zero => simp [dot]
    | succ k ih =>
      rw [dot,dot,dot,ih,Nat.mul_add,Nat.add_mul,Nat.mul_add]
      grind
  intro f g le
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold partialLaw
  generalize List.replicate m 1 = L
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [dot,dot]
    apply Nat.add_le_add ih
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (le _)) (Nat.mul_le_mul_left _ (le _))))

theorem on_keys {f g : ShapeFn} (p : Nat) (H : Trials) (D : Shares)
    (e : ∀ k ∈ keys D, f k = g k) : due p H D f = due p H D g := by
  have row (x : Curve × Nat) (hx : x ∈ D) : curve x.1 f = curve x.1 g := by
    have h : ∀ y ∈ x.1, f y.1 = g y.1 := fun y hy =>
      e _ (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩)
    generalize x.1 = R at h ⊢
    induction R with
    | nil => rfl
    | cons y R ih =>
      cases y
      rw [curve,curve,h _ (List.mem_cons_self ..),ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
  unfold due spend tally
  rw [List.map_congr_left (fun x hx => congrArg (x.2*·) (row x hx))]

theorem lift_points {F G : ShapeFn → Nat} (a : PosLin F) (b : PosLin G)
    (L : List Nat) (le : ∀ k ∈ L, F (point k) ≤ G (point k))
    (f : ShapeFn) (zero : ∀ k, k ∉ L → f k = 0) :
    F f ≤ G f := by
  induction L generalizing f with
  | nil =>
    have e : f = fun _ => 0 := funext fun k => zero k (by simp)
    rw [e]
    have h := a.1 (fun _ => 0) (fun _ => 0) 1
    simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] at h
    omega
  | cons i L ih =>
    let t := fun k => if k=i then 0 else f k
    have eq : f = fun k => t k + f i * point i k := by
      funext k; by_cases e : k=i <;> simp [t,point,e]
    have h := ih (fun _ m => le _ (List.mem_cons_of_mem i m)) t (by
      intro k hk
      by_cases e : k=i
      · simp [t,e]
      simp [t,e,zero k (by simp [e,hk])])
    conv => lhs; rw [eq,a.1]
    conv => rhs; rw [eq,b.1]
    exact Nat.add_le_add h (Nat.mul_le_mul_left _ (le i (by simp)))

theorem backed_sound {p h m : Nat} {H : Trials} {D : Shares}
    (ok : backed p H h m D) (f : ShapeFn) : due p H D f ≤ supply p H h m f := by
  simp only [backed,List.all_eq_true,decide_eq_true_eq] at ok
  let t : ShapeFn := fun k => if k ∈ keys D then f k else 0
  rw [on_keys (g := t) p H D (fun k hx => (if_pos hx).symm)]
  apply Nat.le_trans (lift_points (due_linear ..) (supply_linear ..) _ ok t
    (fun k e => if_neg e))
  apply (supply_linear ..).2
  intro k; unfold t; split <;> omega

end NDCSGeneral.Q3.Deep
