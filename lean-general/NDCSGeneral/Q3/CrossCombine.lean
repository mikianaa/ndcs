import NDCSGeneral.Q3.CentreDone
namespace NDCSGeneral.Q3.Thirteen
open DP Sieve Three Cells Forward Twelve
set_option maxHeartbeats 3000000
variable {A B C D U : ListAt} {a b c : Nat} {F G H : Nat → Test}

def goal := 2880*10^33
def Twin (U C : ListAt) := Priced (thrice (rowFee (lists U U C))) goal

theorem reduce_price (h : Priced F a) (l : a ≤ b) : Priced F b :=
  Nat.le_trans h (Nat.mul_le_mul_left _ l)

theorem twin (d : Priced (chargeU D) a) (e : Priced (chargeU C) b) (l : a+a+b ≤ goal) :
    Twin D C := reduce_price (price_three d d e) l

theorem twice_le (x : Priced F a) (y : Priced G a)
    (l : ∀ p S, H p S + H p S ≤ F p S + G p S) : Priced H a := by
  have z := pr_le (F := fun p S => H p S + H p S) (G := fun p S => F p S + G p S)
    (fun p _ S _ => l p S)
  rw [bill_add,bill_add] at z
  have k := Nat.mul_le_mul_left weight z
  rw [Nat.mul_add,Nat.mul_add weight] at k
  unfold Priced at *
  omega

theorem twins_contra {s : Family} {b r : Int}
    (cov : Covers s) (g : Good s b r) (dom : ∀ n, mass4 s b r n ≤ lists A B C n)
    (u : Twin A C) (v : Twin B C) : False := by
  apply contradiction3 cov g (lists_max A B C) dom _ (by decide +kernel : goal < _)
  exact twice_le u v (by intro p S; simp only [thrice,rowFee,lists_cap]; omega)

theorem price_add (x : Priced F a) (y : Priced G b) (l : ∀ p, Leaf p → ∀ S, (∀ i ∈ S, Leaf i) →
    H p S ≤ F p S + G p S) : Priced H (a+b) := by
  have z := pr_le (G := fun p S => F p S + G p S) l
  rw [bill_add] at z
  apply Nat.le_trans (Nat.mul_le_mul_left _ z)
  rw [Nat.mul_add,Nat.mul_add (den schedule beginList)]
  exact Nat.add_le_add x y

theorem triple_price_of (x : Priced F a) : Priced (thrice F) (a+a+a) := by
  unfold Priced thrice
  rw [bill_add,bill_add,Nat.mul_add,Nat.mul_add,Nat.mul_add (den schedule beginList),
    Nat.mul_add (den schedule beginList)]
  exact Nat.add_le_add (Nat.add_le_add x x) x

theorem pair_price_of (e : Nat) : Priced (thrice (pairFee e)) (125*10^33) := by
  have z := pair_bound (W := 3*weight) (A := 125*10^33) (e := e) (strip_nd 4 16380)
    (fun _ m => start_leaf m) (valid_schedule 4 16380) (by
      intro p mp q mq ne _
      have u : Leaf p := start_leaf mp
      have v : Leaf q := start_leaf mq
      have low {p : Nat} (hp : Leaf p) : 8 ≤ 2*p-schedule p ∧ (p ≠ 5 → 12 ≤ 2*p-schedule p) := by
        by_cases k : p=5
        · subst p; decide
        have t := floor12 ⟨hp,by have := Nine.tiers hp; omega⟩
        exact ⟨by omega,fun _ => t⟩
      by_cases k : p=5
      · exact Nat.le_trans (by decide : 4*(3*weight) ≤ 125*10^33*8*12)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (low u).1) ((low v).2 (by omega)))
      exact Nat.le_trans (by decide : 4*(3*weight) ≤ 125*10^33*12*8)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((low u).2 k)) (low v).1))
  unfold Priced thrice beginList
  rw [bill_add,bill_add,Nat.mul_add,Nat.mul_add,Nat.mul_comm (den schedule _) _]
  rw [Nat.mul_assoc] at z
  omega

end NDCSGeneral.Q3.Thirteen
