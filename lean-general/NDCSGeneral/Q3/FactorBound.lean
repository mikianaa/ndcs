import NDCSGeneral.Q3.FactorSplit
namespace NDCSGeneral.Q3.Eleven.Factor
open DP Sieve Three Grid Twenty Pure Tail After Next
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000


variable {r u v w : Vec} {B : Choice} {T R : Trials} {U c : Nat}

theorem receipt_bound (sz : T.length + R.length ≤ 4)
    (h : receipt r u v w B T R U c) : due r u v w B T R ≤ c := by
  simp only [receipt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨q,p⟩,b⟩,rfl⟩ := h
  rw [←basis_size] at p ⊢
  refine four_bound (L := basis) (U := U) (fun X Y Z S i =>
    contribution r u v w (schedule B) T R (quoteAt i) X Y Z S) ?_
  intro X x Y y Z z S s
  obtain ⟨g,m,e,t⟩ := exhaustive X x Y y Z z
  have a := q g m
  simp only [checkGroup,Bool.and_eq_true,List.all_eq_true] at a
  have l := a.1.2 (X,Y,Z) t
  have d := a.2 S s
  rw [part_eq] at l
  rw [←e,rest_eq] at d
  have k := a.1.1
  generalize (List.foldl suggest 0 _ + mask 707) = A at k l d
  rw [←basis_size] at k l
  simp only [←basis_size] at d
  refine box_le (enclose p k l d.1 d.2 ?_) ?_
  · intro i mi
    unfold part rest
    rw [value_eq]
    exact Nat.le_trans (price_mono r u v w (schedule B) sz x y z s (g := fun _ => 10^15)
      (quote_small i mi)) b
  · intro i _
    exact Nat.le_of_eq (value_eq r u v w (schedule B) T R (quoteAt i) X Y Z S).symm

end NDCSGeneral.Q3.Eleven.Factor
