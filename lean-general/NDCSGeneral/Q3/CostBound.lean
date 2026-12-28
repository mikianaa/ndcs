import NDCSGeneral.Q3.CostExchange
namespace NDCSGeneral.Q3.Twelve
open DP Sieve Three Cells
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable {B X D : Trials} {k : Model} {m price : Nat}

def chosen (D B : Trials) := B.filter fun p => decide (p ∈ D)

theorem chosen_mem (D B : Trials) : chosen D B ∈ choices B := by
  induction B with
  | nil => simp [chosen,choices]
  | cons p B ih =>
    rw [choices]
    by_cases e : p ∈ D
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih,by simp [chosen,e]⟩
    apply List.mem_append_left
    simpa [chosen,e] using ih

theorem chosen_bill (D B : Trials) (k : Model) :
    bill schedule (payCost D k) B [] ≤ bill schedule (payCost (chosen D B) k) B [] := by
  apply bill_mono
  intro p m S h
  have y : p ∈ chosen D B ↔ p ∈ D := by simp [chosen,m]
  have e : freeN D S = freeN (chosen D B) S := by
    apply free_eq
    intro i g
    have t := (h i g).resolve_left (by simp)
    simp [chosen,t]
  by_cases a : p ∈ D <;> simp [payCost,y,a,normalCost,e]

theorem cost_bound (nb : B.Nodup) (v : valid schedule B) (nx : X.Nodup) (px : ∀ i ∈ X, Usable i)
    (ds : ∀ i ∈ X, i ∉ B) (best : Best B.reverse X) (size : D.length ≤ B.length)
    (ok : let z := scanCost B.reverse k X (start weight lastBin)
          checkCost B k z.1 z.2 price = true) :
    weight*bill schedule (payCost D k) (B++X) [] ≤ den schedule (B++X)*(price*10^33) := by
  have vd : valid schedule B.reverse := fun p h => v _ (List.mem_reverse.mp h)
  have o : Best B.reverse ([]++B.reverse) := fun _ _ _ m no => False.elim (no m)
  have l : D.length ≤ B.reverse.length := by simpa using size
  have pre := cost_prefix (P := []) (B := B.reverse) ((List.reverse_perm B).nodup_iff.mpr nb) vd o l nx px
    (by simpa using ds) best initial k
  simp only [List.nil_append,den_reverse] at pre
  have e := bill_join (payCost D k) B X []
  rw [mass,mass,List.append_nil] at e
  rw [e,den_append]
  apply rank_join (Nat.mul_le_mul_left weight (chosen_bill D B k)) pre
  have nd : (B++X).Nodup := List.nodup_append.mpr
    ⟨nb,nx,fun i h j g a => ds j g (a ▸ h)⟩
  have r := slot_length (L := chosen D (B++X)) (R := D)
    (List.filter_sublist.nodup nd) (fun i m => of_decide_eq_true (List.mem_filter.mp m).2)
  rw [chosen,List.filter_append,List.length_append] at r
  have count : spots D X ≤ B.length-(chosen D B).length := by
    unfold spots chosen; omega
  dsimp only [checkCost] at ok
  apply Nat.le_trans _ (of_decide_eq_true (List.all_eq_true.mp ok _ (chosen_mem D B)))
  unfold invoiceCost
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_right _ count)))

def BoundCost (h : Nat) (k : Model) (price : Nat) :=
  ∀ D : Trials, D.length ≤ h →
    weight*bill schedule (payCost D k) early [] ≤ den schedule early*(price*10^33)

theorem price_ok (e : strip 5 m = B) (le : 5+m ≤ 4096)
    (ok : bestOK B (segment (5+m) (4096-(5+m))) = true)
    (audit : CostCheck B k (5+m) price) : BoundCost B.length k price := by
  intro D size
  let X := strip (5+m) (4096-(5+m))
  have eq : early=B++X := by
    rw [←e]; unfold early X
    rw [←strip_add,show m+(4096-(5+m))=4091 by omega]
  have sx : X=segment (5+m) (4096-(5+m)) := strip_segment (by omega)
  have nb : B.Nodup := e ▸ strip_nd 5 m
  have v : valid schedule B := e ▸ valid_schedule 5 m
  have ds : ∀ i ∈ X, i ∉ B := by
    rw [←e]
    intro i h g
    exact Nat.not_le_of_gt (strip_mem.mp h).1 (strip_mem.mp g).2.1
  rw [eq]
  apply cost_bound (B := B) (X := X) nb v (strip_nd _ _) (fun i h => usable_strip (by omega) h)
    ds (best_checked (by rw [sx]; exact ok)) size
  rw [sx]
  exact audit

end NDCSGeneral.Q3.Twelve
