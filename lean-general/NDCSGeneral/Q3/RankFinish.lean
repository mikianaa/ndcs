import NDCSGeneral.Q3.RankPrefix
import NDCSGeneral.Q3.RankCheck2
import NDCSGeneral.Q3.RankCheck3
import NDCSGeneral.Q3.RankCheck4

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {B X D : List Nat} {k p m : Nat}
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

def bestOK (B X : List Nat) :=
  B.all fun a => X.all fun b => decide (2*a-schedule a ≤ 2*b-schedule b)

theorem best_checked (h : bestOK B X = true) : Best B.reverse X := by
  simp only [bestOK,List.all_eq_true,decide_eq_true_eq] at h
  intro a ha b hb _
  exact h a (List.mem_reverse.mp ha) b hb

theorem usable_strip {a n : Nat} (ha : 5 ≤ a) (m : p ∈ strip a n) : Usable p := by
  have e := strip_mem.mp m
  have h : Leaf p := ⟨e.2.2.1,e.2.2.2.2⟩
  have := h.ordinary.2.2.1
  exact ⟨h,by omega⟩

def RankPrice (k : Nat) := ∀ D : List Nat, D.length ≤ k →
  weight * bill schedule (rankedPay D k) early [] ≤ den schedule early * rankLimit

theorem ranked_early (sz : B.length=k) (e : strip 5 m = B) (le : 5+m≤4096)
    (ok : bestOK B (segment (5+m) (4096-(5+m))) = true)
    (audit : auditRank k (5+m) B) : RankPrice k := by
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
  apply rank_price (B := B) (X := X) nb v (strip_nd _ _) (fun i h => usable_strip (by omega) h)
    ds (best_checked (by rw [sx]; exact ok)) size sz
  rw [sx]
  exact audit

theorem price_rank2 : RankPrice 2 :=
  ranked_early (m:=6) (B:=[7,11]) rfl (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) ranked2

theorem price_rank3 : RankPrice 3 :=
  ranked_early (m:=8) (B:=[7,11,13]) rfl (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) ranked3

theorem price_rank4 : RankPrice 4 :=
  ranked_early (m:=12) (B:=[7,11,13,17]) rfl (by rw [strip_segment (by decide)]; decide +kernel)
    (by decide) (by decide +kernel) ranked4

end NDCSGeneral.Q3.Cells
