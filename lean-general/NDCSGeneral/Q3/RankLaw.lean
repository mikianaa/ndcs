import NDCSGeneral.Q3.RankExchange

namespace NDCSGeneral.Q3.Cells
open DP Sieve Three
variable {P B D X : List Nat} {p k : Nat} {w : State}

theorem tensor (P B : List Nat) (f : Test) : mass schedule (P++B) f =
    mass schedule P (fun S => mass schedule B (fun T => f (S++T))) := by
  induction P generalizing f with
  | nil => rfl
  | cons p P ih =>
    rw [List.cons_append,mass,ih,mass]
    apply agree
    intro S _
    rw [←linear]
    rfl

theorem free_join {S T : List Nat} (h : ∀ r ∈ S, r ∉ B) (sub : T ⊆ B) :
    freeN B (S++T) = S.length := by
  have a : S.filter (fun r => decide (r ∉ B)) = S := List.filter_eq_self.mpr
    (fun r m => decide_eq_true (h _ m))
  have b : T.filter (fun r => decide (r ∉ B)) = [] := List.filter_eq_nil_iff.mpr
    (by intro r m; simp [sub m])
  rw [freeN,List.filter_append,a,b,List.append_nil]

theorem free_blend (nd : (P++B).Nodup) (k p : Nat) :
    mass schedule (P++B) (priceD B k p) =
      mass schedule P (fun S => blended B k p S.length false) := by
  rw [tensor]
  apply agree
  intro S hs
  unfold blended
  apply agree
  intro T ht
  have dis : ∀ r ∈ S, r ∉ B := fun r m t => (List.nodup_append.mp nd).2.2 r (hs.subset m) r t rfl
  rw [priceD,List.length_append,free_join dis ht.subset]
  rfl

theorem marked_blend (P B : List Nat) (k p : Nat) :
    mass schedule (P++B) (earlyRank k p) =
      mass schedule P (fun S => blended B k p S.length true) := by
  rw [tensor]
  apply agree
  intro S _
  unfold blended
  apply agree
  intro T _
  rw [earlyRank,List.length_append]; rfl

theorem rank_cap (k t j i : Nat) : rankFee k t j i ≤ 2*10*2^j := by
  have := Nat.le_trans (Nat.sub_le _ (enough i (k-1))) (enough_max j (k-1))
  have := Nat.sub_le (2^j) (2^i)
  simp only [rankFee]
  omega

theorem blended_cap (v : valid schedule B) (k p j : Nat) (m : Bool) :
    blended B k p j m ≤ 2*(den schedule B*(10*2^B.length))*2^j := by
  have n := normal v (2*10*2^(j+B.length))
  apply Nat.le_trans (m := mass schedule B (fun _ => 2*10*2^(j+B.length)))
  · apply mono
    intro S hs
    exact Nat.le_trans (rank_cap ..) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs.length_le _)))
  rw [n,Nat.pow_add]; exact Nat.le_of_eq (by ac_rfl)

theorem ranked_unit (nd : (P++B).Nodup) (v : valid schedule B)
    (ord : Best B (P++B)) (size : D.length ≤ B.length) (hp : Usable p)
    (st : Bounds schedule P weight lastBin w) (k : Nat) :
    weight*mass schedule (P++B) (rankedPay D k p) ≤
      den schedule (P++B)*(2*p-schedule p)*rankUnit B k p w (decide (p ∈ D)) := by
  have e : mass schedule (P++B) (rankedPay D k p) ≤
      mass schedule P (fun S => blended B k p S.length (decide (p ∈ D))) := by
    unfold rankedPay
    split
    · next m =>
        rw [decide_eq_true m,marked_blend]; exact Nat.le_refl _
    next m =>
      rw [decide_eq_false m,←free_blend nd]
      exact place nd (List.nodup_append.mp nd).2.1 (List.subset_append_right ..) ord size k p
  have hd : 0 < 2*p-schedule p := Nat.lt_of_lt_of_le (by decide) (floor12 hp)
  have f := fee_bound (c := den schedule B*(10*2^B.length)) st
    (fun j => blended B k p j (decide (p ∈ D))) (fun j _ => blended_cap v k p j _) hd
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  apply Nat.le_trans f
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ceiling _ _ (den_pos v)))
  rw [den_append]
  unfold rankUnit
  exact Nat.le_of_eq (by ac_rfl)

end NDCSGeneral.Q3.Cells
