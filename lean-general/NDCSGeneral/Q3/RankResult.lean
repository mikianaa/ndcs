import NDCSGeneral.Q3.RankFinish

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {s : Family} {b z : Int} {q k p : Nat} {D X : List Nat}

theorem point_scale {a d : Nat} (h : 12*a ≤ 2*d) :
    weight*(a+a) ≤ d*(334*10^33) := by
  unfold weight
  omega

theorem point_fee (nd : X.Nodup) (v : valid schedule X) (px : ∀ i ∈ X, Usable i) (q : Nat) :
    weight * bill schedule (extra4 q) X [] ≤ den schedule X * (334*10^33) := by
  by_cases m : q ∈ X
  · have eq : extra4 q = fun i S => single q 1 i S + single q 1 i S := by
      funext i S; simp only [extra4,single,Nat.mul_one]; split <;> rfl
    rw [eq,bill_add]
    exact point_scale (Nat.le_trans (Nat.mul_le_mul_right _ (floor12 (px q m)))
      (single_price (by decide) (Nat.mul_one q) nd v))
  have h : bill schedule (extra4 q) X [] = 0 := by
    apply bill_vanish
    intro i mi _
    exact if_neg (fun e : i=q => m (e ▸ mi))
  rw [h,Nat.mul_zero]
  exact Nat.zero_le _

theorem rank_early (u : Rules s b z k D q) (hk : 2 ≤ k) (h : RankPrice k) :
    weight*bill schedule (row s b z 2) early [] ≤ den schedule early*(rankLimit+334*10^33) := by
  have px : ∀ i ∈ early, Usable i := fun _ m => usable_strip (by decide) m
  have e : bill schedule (row s b z 2) early [] ≤
      bill schedule (fun p S => rankedPay D k p S + extra4 q p S) early [] := by
    apply bill_mono
    intro p m S sub
    exact ranked_bound u hk (px p m) (fun i n => (px i ((sub i n).resolve_left (by simp))).1)
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [bill_add,Nat.mul_add,Nat.mul_add (den schedule early)]
  exact Nat.add_le_add (h D u.size) (point_fee (strip_nd 5 4091) (valid_schedule _ _) px q)

theorem rank_tail_row (h : Long s b z) (hp : Leaf p) (S : List Nat) :
    row s b z 2 p S ≤ sixFee p S.length := by
  have no : ¬ Extra s b z p := fun e => h.2.1 (short_one.mpr ⟨p,hp,e⟩)
  have m := omit_pivot (p := p) (f := more s b z) (fun _ => bit_le _) (by simp [more,bit,no]) S
  have := capacity_limit (pool_lim s z) S p
  simp only [row,sixFee]
  omega

theorem rank_late (h : Long s b z) :
    weight*mass schedule early.reverse (bill schedule (row s b z 2) late) ≤
      den schedule early*den schedule late*(cost6-firstCost) := by
  apply Nat.le_trans _ suffix_price
  apply Nat.mul_le_mul_left
  apply mono
  intro S _
  apply bill_mono
  exact fun p m R _ => rank_tail_row h ⟨(strip_mem.mp m).2.2.1,(strip_mem.mp m).2.2.2.2⟩ R

theorem rank_margin : rankLimit+334*10^33+(cost6-firstCost)<3*(weight-rest) := by decide +kernel

theorem prove_rank (hk : 2 ≤ k) (h : RankPrice k) : RankTest k := by
  intro s b z cl pay l lo m
  obtain ⟨D,q,u⟩ := rules_exist cl l lo m
  exact due_false (pay_three pay l.1) (glue_front (rank_early u hk h) (rank_late l)) rank_margin

theorem deletions : ∀ s, Covers s → Clean s → NoSix s → ∀ b, Parity s b → AtFive s b → AllLosses s b :=
  deletions_of_ranks (prove_rank (by decide) price_rank2) (prove_rank (by decide) price_rank3)
    (prove_rank (by decide) price_rank4)

end NDCSGeneral.Q3.Cells
