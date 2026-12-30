import NDCSGeneral.Q3.PivotTable

namespace NDCSGeneral.Q3.Pure
open DP Three Twenty Grid

def localScore (r : Vec) (F G : Choice) (τ : Schedules) (e : Coord) :=
  score (e r) (11-e (allocate F G 11)) (e (allocate F G 77)) (τ e) (midway F G e)

def weightAt (w : Vec) (τ : Schedules) (X : Trials) : Vec :=
  ⟨w.a*baseDen (τ Vec.a) X, w.b*baseDen (τ Vec.b) X,
   w.c*baseDen (τ Vec.c) X, w.d*baseDen (τ Vec.d) X⟩

theorem weight_law (w : Vec) (τ : Schedules) (X : Trials) (f : Coord → Nat) :
    vs w (fun e => baseDen (τ e) X*f e) = vs (weightAt w τ X) f := by
  simp only [weightAt,vs,Nat.mul_assoc]

theorem sum_menu (r w : Vec) {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (τ : Schedules) (p : Nat) (H : Trials) :
    vs w (fun e => onePivot (τ e) (localScore r F G τ e) p H) ≤
      subsets H (fun T R => menu r (allocate F G 11) (allocate F G 77) w τ p T R (allocate F G p)) := by
  unfold vs onePivot
  simp only [←subsets_mul,←subsets_add]
  apply subsets_mono
  intro T R _
  have b := menu_bound (r := r) (u := allocate F G 11) (v := allocate F G 77)
    (w := w) (τ := τ) (p := p) (T := T) (R := R) hf hg (factors id T*p)
    (by rintro rfl; simp [factors])
  have he (k a : Nat) : Grid.hinge (10*2^k) a = fun x => 10*(2^k*x)-a := by
    funext x; simp only [Grid.hinge,Nat.mul_assoc]
  simpa only [jointEntry,entry,vs,localScore,score,midway,allocate,mid,he,Nat.mul_assoc] using b

def combined (r w : Vec) (F G : Choice) (τ : Schedules) (Y : Trials) : Trials → Trials → Nat
  | [], H => vs w fun e => select10 (τ e) H (sift (τ e) (localScore r F G τ e) Y)
  | p::X, H =>
    subsets H (fun T R => menu r (allocate F G 11) (allocate F G 77)
      (weightAt w τ (X++Y)) τ p T R (allocate F G p)) + combined r w F G τ Y X (p::H)

theorem prefix_upper (r w : Vec) {F G : Choice} (hf : Allowed false F) (hg : Allowed false G)
    (τ : Schedules) (X Y H : Trials) :
    vs w (fun e => prefix10 (τ e) (localScore r F G τ e) Y X H) ≤ combined r w F G τ Y X H := by
  induction X generalizing H with
  | nil => exact Nat.le_refl _
  | cons p X ih =>
    simp only [prefix10,vs_add,weight_law,combined]
    exact Nat.add_le_add (sum_menu _ _ hf hg _ _ _) (ih _)

def Weighted (r : Vec) (F G : Choice) (M : Nat) :=
  ∀ n, M ≤ 11+n → ∀ τ : Schedules,
    (∀ e ∈ [Vec.a,Vec.b,Vec.c,Vec.d], legal (τ e) (strip 11 n)) →
    ∀ X Y, X++Y = strip 11 n → ∀ w,
    target r (allocate F G 11) (allocate F G 77) (weightAt w τ (strip 11 n)) ≤
      combined r w F G τ Y X []

theorem weighted {r : Vec} {F G : Choice} {M : Nat} (hf : Allowed false F) (hg : Allowed false G)
    (h : AllAdaptive r F G M) : Weighted r F G M := by
  intro n l τ t X Y eq w
  apply Nat.le_trans _ (prefix_upper r w hf hg τ X Y [])
  rw [target,←weight_law]
  apply vs_mono
  intro e m
  rw [Nat.mul_comm]
  have a : Adaptive (e r) (midway F G e) M := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  unfold localScore
  simp only [allocate,mid_coord e m]
  exact a n l (τ e) (t e m) X Y eq

end NDCSGeneral.Q3.Pure
